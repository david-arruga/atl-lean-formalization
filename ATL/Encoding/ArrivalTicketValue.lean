import ATL.Encoding.ArrivalLayerHalt

/-! A big-endian address register. A carry may extend the register
on reaching the exclusive endpoint. It never needs a wider tag. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Wire.Pull.Header Wire.Pull.Arithmetic Complexity.IndexOrder

def advanceBits (w : Word) := (inc w.reverse).1.reverse

def Represents (u b : Nat) (w : Word) : Prop :=
  value w = b ∧ (b < u → w.length = indexWidth u)

theorem initial {u b : Nat} (h : b < u) : Represents u b (Tags.field u (build b)) := by
  let i : Fin u := ⟨b,h⟩
  rw [Tags.field_eq i]
  exact ⟨index i,fun _ => by simp [putIndex_length]⟩

theorem digits {u b : Nat} {w : Word} (r : Represents u b w) (h : b < u) :
    w = Tags.field u (build b) := by
  have g := initial h
  exact Complexity.IndexOrder.unique _ _ ((r.2 h).trans (g.2 h).symm) (r.1.trans g.1.symm)

theorem fit (s : Word) (h : number s + 1 < 2^s.length) :
    (inc s).1.length = s.length := by
  induction s with
  | nil => simp [nil_number] at h
  | cons b s ih =>
    cases b with
    | false => rfl
    | true =>
      rw [cons_number,List.length_cons,Nat.pow_succ,Bool.toNat_true] at h
      rw [inc]
      exact congrArg Nat.succ (ih (by omega))

theorem succ {u b : Nat} {w : Word} (r : Represents u b w) (h : b < u) :
    Represents u (b+1) (advanceBits w) := by
  have e : number w.reverse = b := by rw [number,List.reverse_reverse,r.1]
  refine ⟨(inc_value _).trans (congrArg (· + 1) e),?_⟩
  intro lt
  have p := Nat.lt_of_lt_of_le lt (indexWidth_fits u)
  have f : number w.reverse + 1 < 2^w.reverse.length := by
    rw [e,List.length_reverse,r.2 h]
    exact p
  rw [advanceBits,List.length_reverse,fit _ f,List.length_reverse,r.2 h]

end ATL.Encoding.Listed.Forward.Ticket
