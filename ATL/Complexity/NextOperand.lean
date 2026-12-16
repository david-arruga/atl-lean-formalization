import ATL.Complexity.IndexLift

/-! The first pass supplies false on auxiliary vertices without a
child read. The second pass reads the stored bit at every vertex. -/
namespace ATL.Complexity.NextOperand
open WordISA NextCode WordPath

def Keep (f g : File) := g.i = f.i ∧ IndexSimulation.Same f g

theorem trans {f g h : File} (a : Keep f g) (b : Keep g h) : Keep f h :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

theorem bit (x : Bool) {B : Nat} (h : 1 ≤ B) : x.toNat ≤ B := by cases x <;> simp [h]

variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)

def Reads (src : Nat) :=
  ∀ i : Fin a.n, if all then
    (if i.val < a.q then m.bits (src+i.val) = (t i).toNat else t i = false)
  else m.tmp i.val = (t i).toNat

variable (f : File) {B : Nat}

theorem load (one : 1 ≤ B) (size : a.n ≤ B) (room : f.src+a.q ≤ B)
    (read : Reads a m all t f.src) (i : Fin a.n) :
    ∃ n ≤ 3, ∃ u, Path (cpu a) B
      ⟨if all then .cutoff else .temp,{f with u := i.val},m⟩ n
      ⟨.combine all,{f with u := u,h := (t i).toNat},m⟩ := by
  have iv : i.val ≤ B := by omega
  have e := read i
  cases all with
  | false =>
    change m.tmp i.val = (t i).toNat at e
    refine ⟨1,by decide,i.val,?_⟩
    rw [← e]
    exact .step rfl ⟨iv,Nat.le_trans (Nat.le_of_eq e) (bit _ one)⟩ (.refl _)
  | true =>
    simp only [if_true] at e ⊢
    have test : (cpu a).tick ⟨.cutoff,{f with u := i.val},m⟩ =
        ⟨if i.val < a.q then .address else .pending,{f with u := i.val},m⟩ := rfl
    by_cases h : i.val < a.q
    · rw [if_pos h] at e
      refine ⟨3,by decide,f.src+i.val,.step rfl ⟨iv,show a.q ≤ B by omega⟩ ?_⟩
      rw [test,if_pos h,← e]
      have ad : f.src+i.val ≤ B := by omega
      exact .step rfl ⟨show f.src ≤ B by omega,iv,ad⟩
        (.step rfl ⟨ad,Nat.le_trans (Nat.le_of_eq e) (bit _ one)⟩ (.refl _))
    · rw [if_neg h] at e
      refine ⟨2,by decide,i.val,.step rfl ⟨iv,show a.q ≤ B by omega⟩ ?_⟩
      rw [test,if_neg h,e]
      exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _)

theorem combine (one : 1 ≤ B) (v w : Bool) (j : Nat) (l : j ≤ B)
    (h : m.rows.link j ≤ B) :
    Path (cpu a) B ⟨.combine all,{f with v := v.toNat,h := w.toNat,j := j},m⟩ 2
      ⟨.check all,{f with v := (WordFold.combine all v w).toNat,h := w.toNat,j := m.rows.link j},m⟩ := by
  have vv := bit v one
  have ww := bit w one
  have c := bit (WordFold.combine all v w) one
  cases all <;> cases v <;> cases w <;>
    exact .step rfl ⟨vv,ww,c⟩ (.step rfl ⟨l,h⟩ (.refl _))

end ATL.Complexity.NextOperand
