import ATL.Encoding.RelationStackNumbers

/-! Convert a selected equal-width stream in place. The original
width is kept outside the workspace. Its copy is consumed by the
local program. The last sweep saves the unary result and clears the
workspace without disturbing any other field. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type}

def numeralCode : Numbering Numeral.PC 12 where
  encode
    | .next => 0
    | .read => 1
    | .twice false => 2
    | .twice true => 3
    | .second false => 4
    | .second true => 5
    | .move false => 6
    | .move true => 7
    | .emit => 8
    | .rewind => 9
    | .flip => 10
    | .done => 11
  decode i := match i.val with
    | 0 => .next
    | 1 => .read
    | 2 => .twice false
    | 3 => .twice true
    | 4 => .second false
    | 5 => .second true
    | 6 => .move false
    | 7 => .move true
    | 8 => .emit
    | 9 => .rewind
    | 10 => .flip
    | _ => .done
  decode_encode p := by cases p <;> first | rfl | (rename_i b; cases b <;> rfl)
  encode_decode i := by revert i; decide

def fieldBank (s : Data Extra) (w : Data (Fin 3)) (t : Data SweepLane) : Data PairLane :=
  joinData (joinData (joinData emptyData s) w) t

def openField (i : Extra) (j : Fin 3) : Plan PairLane := route fun
  | .inl (.inl (.inl k)) => match k.val with
    | 2 => some (.inl (.inl (.inr i)))
    | 3 => some (.inl (.inr j))
    | _ => none
  | x => some x

def closeField (i : Extra) : Plan SweepLane := route fun
  | .inl _ => none
  | .inr k => if k = i then some (.inl 1) else some (.inr k)

def replaceField (s : Data Extra) (i : Extra) (v : Word) : Data Extra :=
  fun k => if k = i then v else s k

def fieldStage (i : Extra) (j : Fin 3) (next : R) :=
  let D := routed Numeral.prog .next next (closeField i)
  splice (sendTo D.start (openField i j)) (extendStage (extendStage D))

def fieldCode : FiniteCode (stageType (fieldStage 0 0 ())) :=
  ⟨_,Numbering.unit.sum (numeralCode.sum Numbering.unit)⟩

variable (next : R) (s : Data Extra) (w : Data (Fin 3)) (t : Data SweepLane)
  (i : Extra) (j : Fin 3) {q : Nat} (xs : List (Fin q))

theorem open_field (a : s i = Numeral.binary xs) (b : w j = Stack.unary (indexWidth q)) :
    apply (openField i j) (fieldBank s w t) =
      joinData (joinData (joinData (pack (Numeral.next q (Numeral.binary xs) []).data) s) w) t := by
  apply pair_ext
  · apply sweep_ext
    · change {Stack.uniform [] with right := s i, width := w j} =
        (Numeral.next q (Numeral.binary xs) []).data
      rw [a,b]
      rfl
    · rfl
  · rfl
  · rfl

theorem close_field :
    apply (closeField i) (joinData (pack (Numeral.ready xs).data) s) =
      joinData emptyData (replaceField s i (Numeral.unary xs)) := by
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    by_cases h : j = i
    · subst j
      simp [apply,closeField,route,source,joinData,replaceField]
      rfl
    · simp [apply,closeField,route,source,joinData,replaceField,h]
      rfl

theorem field_run (a : s i = Numeral.binary xs) (b : w j = Stack.unary (indexWidth q)) :
    let D := fieldStage i j next
    Transfer D D.start (fieldBank s w t) (1+(Numeral.time xs+2)) next
      (fieldBank (replaceField s i (Numeral.unary xs)) w t) := by
  let D := routed Numeral.prog .next next (closeField i)
  have f := sent D.start (openField i j) (fieldBank s w t)
  rw [open_field s w t i j xs a b] at f
  have g := routed_local Numeral.prog next (closeField i) s (Numeral.first xs)
  rw [close_field] at g
  exact splice_run _ _ f (extended_transfer (extended_transfer g w) t)

end ATL.Encoding.Listed.Relation.StackSweep
