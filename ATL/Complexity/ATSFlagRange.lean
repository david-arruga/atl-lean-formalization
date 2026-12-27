import ATL.Complexity.ATSFlagIndex

/-! Indexed concatenation, including a zero-trip loop. Both the count
and each body call are computed from the same original context. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex
variable {X J K Q : Type} {C : Context X} {n : X → Nat}

def concat (n : X → Nat) (f : Item n → Word) (x : X) :=
  (List.finRange (n x)).flatMap (fun i => f ⟨x,i⟩)

def total (n : X → Nat) (f : Item n → Word) (x : X) (i : Nat) :=
  if h : i < n x then f ⟨x,⟨i,h⟩⟩ else []

theorem concat_eq (f : Item n → Word) (x : X) :
    (List.range (n x)).flatMap (total n f x) = concat n f x := by
  have eq : (List.finRange (n x)).map Fin.val = List.range (n x) := by
    apply List.ext_getElem <;> simp
  rw [← eq,List.flatMap_map,concat]
  congr 1
  funext i
  exact dif_pos i.isLt

theorem loopBound {n t l B : Nat} (a : n ≤ B) (b : t ≤ B) (c : l ≤ B) :
    n*(3*l+2*t+5)+1 ≤ 5*(B+1)^2 := by
  have m := Nat.mul_le_mul a (show 3*l+2*t+5 ≤ 5*(B+1) by omega)
  rw [Nat.mul_left_comm] at m
  rw [Nat.pow_two,Nat.succ_mul B (B+1),Nat.mul_add 5]
  omega

theorem enterLoop [Listing K] (P : Program Q K Bool) (out : Option K)
    (link : K → Option (Option J)) (s : Stacks K Bool) (i : Nat) :
    (Loop.machine P (masked link) out).enter (wire link)
      (Sum.elim (fun _ : Unit => unary i) s) =
      Loop.point (masked link) s i [] := by
  unfold Program.enter Loop.point Loop.atPhase
  congr 1
  funext k
  cases k with
  | src j =>
    simp only [Program.route,wire,Loop.bank]
    cases masked link j <;> rfl
  | _ => rfl

theorem range (h : Num C n) {f : Item n → Word} (body : Emit (extend h) f) :
    Emit C (concat n f) := by
  obtain ⟨Q,T,lq,lt,P,link,ports,d,g⟩ := reverse body
  obtain ⟨e,l⟩ := (extend h).bound
  obtain ⟨a,b⟩ := h.length
  let D := max a (max d e)
  have orig : Bank C (original C link) := readBank C (fun i => (link i).join)
  apply (h.pair orig).bind (e:=Nat.log2 5+1+(D+1)*2) (Loop.machine P (masked link) (ports ()))
    (wire link) (fun _ => some .out)
  intro x
  let N := C.size x+2
  have ready (i : Nat) (hi : i < n x) :
      Loop.Ready P (ports ()) (N^e) (N^d) (Loop.bank (masked link) (original C link x) i)
        (total n f x i) := by
    let t : Item n := ⟨x,⟨i,hi⟩⟩
    obtain ⟨y,path,yes,res⟩ := g t
    have eq := bank_eq h link t
    rw [total,dif_pos hi]
    refine ⟨?_,y,?_,yes,congrFun res ()⟩
    · have fit := routeFits (l t) link
      erw [eq] at fit
      exact fit
    · unfold Program.enter at path
      erw [eq] at path
      exact path
  have p := Loop.run P (masked link) (ports ()) (original C link x) (total n f x)
    (N^e) (N^d) (n x) ready []
  rw [concat_eq,List.append_nil] at p
  refine ⟨Loop.atPhase .done 0 (concat n f x) (Loop.bank (masked link) (original C link x) 0) Loop.nils Loop.nils,?_,rfl,rfl⟩
  dsimp only
  erw [enterLoop P (ports ()) (J:=C.Port) link]
  refine p.mono (Nat.le_trans (loopBound ?_ ?_ ?_) (grow (N:=C.size x) (d:=D) (Nat.le_refl _) 5 2))
  · have m : n x ≤ N^a := by simpa only [unary,List.length_replicate] using b x ()
    exact Nat.le_trans m (Nat.pow_le_pow_right (by unfold N; omega) (by unfold D; omega))
  · exact Nat.pow_le_pow_right (by unfold N; omega) (by unfold D; omega)
  · exact Nat.pow_le_pow_right (by unfold N; omega) (by unfold D; omega)

end ATL.Complexity.ATSRetained.Family
