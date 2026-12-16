import ATL.Complexity.FoldSimulation

/-! Lift a complete row from the linked-list invariant. The row
number and both base registers are unchanged at return. -/
namespace ATL.Complexity.FoldLift
open WordISA NextCode WordPath NextOperand FoldSimulation IndexMemory
variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)
  {B : Nat}
local notation "M" => WordFold.machine m.rows t all

theorem path {s y : WordFold.State} {d : Nat} (h : Path M B s d y) (one : 1 ≤ B)
    (f : File) (room : f.src+a.q ≤ B) (read : Reads a m all t f.src)
    (align : Aligned s f) :
    ∃ n ≤ 7*d, ∃ g, Keep f g ∧ Path (cpu a) B (encode m all s f) n (encode m all y g) := by
  induction h generalizing f with
  | refl => exact ⟨0,by omega,f,⟨rfl,rfl,rfl⟩,.refl _⟩
  | step live ok _ ih =>
    obtain ⟨u,l,g,e,al,p⟩ := single a m all t one _ f room read align live ok
    obtain ⟨v,k,z,b,q⟩ := ih g (by rw [e.2.1]; exact room) (by rw [e.2.1]; exact read) al
    exact ⟨u+v,by omega,z,trans e b,join p q⟩

theorem row (one : 1 ≤ B) (size : a.n ≤ B) (edges : a.e ≤ B)
    (f : File) (room : f.src+a.q ≤ B) (read : Reads a m all t f.src)
    {G : Fin a.n → List (Fin a.n)} (rep : Represents m.rows a.e G)
    (i : Fin a.n) (idx : f.i = i.val) :
    ∃ n ≤ 7*((G i).length+2), ∃ g, Keep f g ∧
      Path (cpu a) B ⟨.init all,f,m⟩ n
        ⟨.ret all,{g with v := (WordFold.reduce t all (G i)).toNat},m⟩ := by
  have p := WordFold.path m.rows t all (rep i).2 size edges all
  rw [show WordFold.combine all all (WordFold.reduce t all (G i)) =
    WordFold.reduce t all (G i) by cases all <;> simp [WordFold.combine]] at p
  have q : Path M B ⟨.start i.val,all⟩ ((G i).length+2) ⟨.done,WordFold.reduce t all (G i)⟩ :=
    .step rfl ⟨i.isLt,size,Nat.le_trans (limit (rep i).2).1 edges⟩ p
  have r := path a m all t q one f room read (by intro j e; cases e; exact idx)
  rw [show encode m all ⟨.start i.val,all⟩ f = ⟨.init all,f,m⟩ by rw [← idx]; rfl] at r
  exact r

end ATL.Complexity.FoldLift
