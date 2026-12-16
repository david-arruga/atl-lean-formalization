import ATL.Complexity.NextRow

/-! Increasing row order permits a single interval invariant.
No incoming scratch values are assumed for a freshly written slice. -/
namespace ATL.Complexity.NextSweep
open WordISA NextCode WordPath NextOperand IndexMemory NextPass
variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)
  (G : Fin a.n → List (Fin a.n)) {B : Nat}

def cost (l : List (Fin a.n)) :=
  7*(l.map fun i => (G i).length+2).sum + 4*l.length + 1

def Stored (w : Bank) (off : Nat) (l : List (Fin a.n)) :=
  ∀ i ∈ l, w (off+i.val) = (WordFold.reduce t all (G i)).toNat

def Frame (b w : Bank) (lo hi : Nat) :=
  ∀ j, j < lo ∨ hi ≤ j → w j = b j

theorem sweep (l : List (Fin a.n)) (f : File) (v : NextRow.Valid a m all t G B f)
    (b : Bank) (ord : ∀ j (h : j < l.length), l[j].val = f.i+j)
    (last : f.i+l.length = count a all) :
    ∃ d ≤ cost a G l, ∃ g w, IndexSimulation.Same f g ∧
      Stored a all t G w (base all f) l ∧
      Frame b w (base all f+f.i) (base all f+count a all) ∧
      Path (cpu a) B ⟨.row all,f,replace m all b⟩ d ⟨.endPass all,g,replace m all w⟩ := by
  have sz := NextRow.size v
  induction l generalizing f b with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    refine ⟨1,by simp [cost],f,b,⟨rfl,rfl⟩,by simp [Stored],fun _ _ => rfl,?_⟩
    refine .step rfl (check a _ all f B (by omega) sz) ?_
    rw [test,if_neg (by omega)]
    exact .refl _
  | cons i l ih =>
    have e : i.val = f.i := ord 0 (by simp)
    rw [List.length_cons] at last
    obtain ⟨n,h,u,k,s,p⟩ := NextRow.run f v b i e (by omega)
    let w := put b (base all f+f.i) (WordFold.reduce t all (G i)).toNat
    obtain ⟨r,c,g,z,tg,out,frame,q⟩ := ih u (NextRow.keep v s) w
      (by intro j hj
          have := ord (j+1) (by simp [hj])
          rw [List.getElem_cons_succ] at this
          omega) (by omega)
    have be : base all u = base all f := by simp only [base,s.2]
    rw [be] at frame out
    refine ⟨n+r,?_,g,z,⟨tg.1.trans s.1,tg.2.trans s.2⟩,?_,?_,join p q⟩
    · simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at c ⊢
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · rw [frame _ (by omega)]
        simp [w,put,e]
      · exact out x mem
    · intro j hj
      rw [frame _ (by omega)]
      unfold w
      rw [put,if_neg (by omega)]

end ATL.Complexity.NextSweep
