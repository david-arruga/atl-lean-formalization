import ATL.Complexity.MenuRow

/-! Dispatch binds the dense menu port and an old row handle.
Return publishes the two banks and their common live length. -/
namespace ATL.Complexity.MenuController
open MenuBanks SharedTable WordPath PathEmbedding

inductive State (q : Nat) where
  | load (i m : Nat) (t : Table)
  | scan (s : Fin q) (t : Table) (v : WordISA.State MenuCode.PC)
  | done (m : Nat) (t : Table)

variable {k q p B : Nat} (d : Dense k q p)

def tick : State q → State q
  | .load i m t =>
    if h : i < q then .scan ⟨i,h⟩ t (MenuCode.start d ⟨i,h⟩ m (t i)) else .done m t
  | .scan s t v =>
    if MenuCode.cpu.halt v then .load v.f.h v.f.v (set t s.val (MenuCode.result v))
    else .scan s t (MenuCode.cpu.tick v)
  | z => z

def legal (k B : Nat) : State q → Prop
  | .load i m _ => i ≤ q ∧ q ≤ B ∧ k ≤ B ∧ m ≤ B
  | .scan s _ v => s.val < B ∧
      (if MenuCode.cpu.halt v then v.f.h ≤ B ∧ v.f.v ≤ B ∧ v.f.j ≤ k
       else MenuCode.cpu.legal B v)
  | _ => False

def machine : Machine (State q) := ⟨tick d,legal k,fun r =>
  match r with | .done .. => true | _ => false⟩

theorem call (s : Fin q) (t : Table) (qb : q ≤ B) :
    Embeds MenuCode.cpu (machine d) B B (State.scan s t) where
  live _ _ := rfl
  legal _ e h := by
    refine ⟨Nat.lt_of_lt_of_le s.isLt qb,?_⟩
    simp only [e,Bool.false_eq_true,if_false]
    exact h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

def prepared (t : Table) (i : Nat) : Table := fun j =>
  if h : j < q then
    if j < i then overlay (t j) (DenseMachine.row d ⟨j,h⟩) else t j
  else t j

theorem empty (t : Table) : prepared d t 0 = t := by
  funext j
  simp [prepared]

theorem publish (t : Table) (s : Fin q) :
    set (prepared d t s.val) s.val
      (overlay (prepared d t s.val s.val) (DenseMachine.row d s)) =
      prepared d t (s.val+1) := by
  funext j
  by_cases e : j = s.val
  · subst j; simp [MenuBanks.set,prepared,s.isLt]
  · simp [MenuBanks.set,prepared,e,show (j < s.val+1) ↔ (j < s.val) by omega]

end ATL.Complexity.MenuController
