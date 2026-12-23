import ATL.Encoding.RelationStackReaderCodes

/-! The raw input occupies one lane. Write the fixed cap in unary,
charging one sweep per mark and one transfer to the reader. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type} (K : Nat) (next : R)

def markCap := actions {Stack.idle with usedAction := .push true}

def fuelStage : Stage (Fin (K+1)) R Port where
  start := ⟨K,by omega⟩
  input b i := if i.val = 0 then some b else none
  answer _ := none
  rule p _ := match p with
    | ⟨0,_⟩ => (.inr next,keepAll)
    | ⟨i+1,h⟩ => (.inl ⟨i,by omega⟩,markCap)

def fuelData (w : Word) (n : Nat) := pack (Reader.Serial.start n w).data

theorem mark_cap (w : Word) (n : Nat) :
    apply markCap (fuelData w n) = fuelData w (n+1) := by
  unfold markCap fuelData
  rw [actions_eq]
  rfl

theorem fuel_run (w : Word) (i n : Nat) (h : i < K+1) :
    Transfer (fuelStage K next) ⟨i,h⟩ (fuelData w n) (i+1) next (fuelData w (n+i)) := by
  induction i generalizing n with
  | zero => exact .exit (a := keepAll) rfl rfl
  | succ i ih =>
    refine Transfer.more (q := ⟨i,by omega⟩) (a := markCap) rfl rfl ?_
    rw [mark_cap,show n+(i+1) = n+1+i by omega]
    exact ih _ _

def rawReader :=
  let B := parseStage next
  splice (fuelStage K B.start) B

def rawStage : Stage (Fin (K+1) ⊕ ReaderPC) R PairLane :=
  extendStage (extendStage (extendStage (rawReader K next)))

def rawData (w : Word) := soloBank (startBank w)

theorem reader_run (w : Word) :
    ∃ t ≤ K+26*w.length+4,
      match Reader.read K w with
      | none => Reject (rawStage K next) (rawStage K next).start (rawData w) t
      | some l => Transfer (rawStage K next) (rawStage K next).start (rawData w) t
          next (splitData l) := by
  obtain ⟨n,le,h⟩ := Reader.Serial.bound K w
  have g := parse_run next _ _ _ h
  have a := fuel_run K (parseStage next).start w K 0 (by omega)
  rw [Nat.zero_add] at a
  unfold parsed at g
  cases e : Reader.read K w with
  | none =>
    rw [e] at g
    have r := after_reject _ _ a g
    exact ⟨_,by omega,extended_reject (extended_reject (extended_reject r emptyData)
      emptyData) emptyData⟩
  | some l =>
    rw [e] at g
    have r := splice_run _ _ a g
    exact ⟨_,by omega,extended_transfer (extended_transfer (extended_transfer r emptyData)
      emptyData) emptyData⟩

end ATL.Encoding.Listed.Relation.StackSweep
