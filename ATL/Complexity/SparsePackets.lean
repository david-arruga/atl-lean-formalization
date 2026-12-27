import ATL.Complexity.ATSFlagScanPrefix
import ATL.Complexity.LiteralComplete

/-! Framed names. Two zero bits complete any unfinished record,
including a lone escape bit. On a correct stream they add exactly
two empty records. They are charged and never denote a variable. -/
namespace ATL.Complexity.Sparse
open Encoding ATSFlagScan ATSRetained.Family ATSRetained.Family.Access

def packets (xs : List Word) := sequence id xs

theorem consPacket (v : Word) (xs : List Word) :
    packets (v::xs) = flags v ++ packets xs := rfl

theorem unique {xs ys : List Word} (h : packets xs = packets ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons v ys =>
      have l := congrArg List.length h
      rw [consPacket,List.length_append,flags_length] at l
      change 0 = _ at l
      omega
  | cons u xs ih =>
    cases ys with
    | nil =>
      have l := congrArg List.length h
      rw [consPacket,List.length_append,flags_length] at l
      change _ = 0 at l
      omega
    | cons v ys =>
      obtain ⟨rfl,e⟩ := flags_prefix u v (packets xs) (packets ys) h
      exact congrArg (List.cons u) (ih e)

theorem padded : ∀ w : Word, ∃ v xs, w ++ [false,false] = packets (v::xs)
  | [] => ⟨[],[[]],rfl⟩
  | false::w => by
    obtain ⟨v,xs,e⟩ := padded w
    exact ⟨[],v::xs,congrArg (List.cons false) e⟩
  | [true] => ⟨[false],[],rfl⟩
  | true::c::w => by
    obtain ⟨v,xs,e⟩ := padded w
    exact ⟨c::v,xs,congrArg (fun r => true::c::r) e⟩

noncomputable def records (w : Word) := (padded w).choose :: (padded w).choose_spec.choose

theorem recover (w : Word) : packets (records w) = w ++ [false,false] :=
  (padded w).choose_spec.choose_spec.symm

theorem complete (xs : List Word) : records (packets xs) = xs ++ [[],[]] := by
  apply unique
  rw [recover,packets,packets,seq_append]
  rfl

theorem extract {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) :
    ArrayOf C id (fun i => records (w i)) := by
  change Emit C (fun i => packets (records (w i)))
  simp only [recover]
  exact append h (fixed _ _)

end ATL.Complexity.Sparse
