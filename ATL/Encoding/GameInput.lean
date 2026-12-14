import ATL.Encoding.ProfileTable
import ATL.Encoding.Formula

/-! Explicit pointed games share the player and atom headers with the final
formula tree. The parser checks row capacity before reading any successors. -/
namespace ATL.Encoding
open Block

structure GameRow (k p q : Nat) where
  labels : Vector Bool p
  menus : Menus k
  next : Joint menus → Fin q

variable {k p q : Nat}

def GameRow.bits (x : GameRow k p q) : Word :=
  x.labels.toList ++ (positive.seq k).bits x.menus ++ (tableBlock q x.menus).bits x.next

def readRow (k p q : Nat) (w : Word) : Option (GameRow k p q × Word) := do
  let (v,t) ← readMask p w
  let (d,u) ← (positive.seq k).read t
  if fits d (u.length / indexWidth q) then
    let (f,r) ← (tableBlock q d).read u
    some (⟨v,d,f⟩,r)
  else none

theorem rowCapacity (d : Menus k) (q : Nat) (w : Word) :
    fits d (w.length / indexWidth q) = true ↔ entries d * indexWidth q ≤ w.length := by
  rw [fits_iff, Nat.le_div_iff_mul_le (indexWidth_pos q)]

theorem readRow_iff (w : Word) (x : GameRow k p q) (r : Word) :
    readRow k p q w = some (x,r) ↔ w = x.bits ++ r := by
  constructor
  · simp only [readRow, bind, Option.bind_eq_some_iff]
    rintro ⟨⟨v,t⟩,hv,⟨d,u⟩,hd,h⟩
    dsimp only at hd h
    split at h
    · obtain ⟨⟨f,s⟩,hf,e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      rw [(readMask_iff ..).mp hv, ((positive.seq k).exactRead ..).mp hd,
        ((tableBlock q d).exactRead ..).mp hf]
      simp [GameRow.bits]
    · contradiction
  · rintro rfl
    have ok : fits x.menus ((((tableBlock q x.menus).bits x.next) ++ r).length /
        indexWidth q) = true := by
      rw [rowCapacity, List.length_append, tableBlock_length]
      exact Nat.le_add_right ..
    rw [List.length_append] at ok
    simp [GameRow.bits, readRow, readMask_append, roundTrip, ok]

def rowBlock (k p q : Nat) : Block (GameRow k p q) :=
  ⟨GameRow.bits, readRow k p q, readRow_iff⟩

structure GameInput where
  players : Positive
  atoms : Positive
  states : Positive
  start : Fin states.val
  rows : Fin states.val → GameRow players.val atoms.val states.val
  formula : InputFormula players.val atoms.val

namespace GameInput

def game (x : GameInput) : FiniteCGS x.players.val x.states.val x.atoms.val where
  players_pos := x.players.property
  label s a := (x.rows s).labels[a.val] = true
  moveCount s a := ((x.rows s).menus a).val
  moves_pos s a := ((x.rows s).menus a).property
  transition s := (x.rows s).next

def check (x : GameInput) : Bool :=
  x.game.check (fun s a => inferInstanceAs (Decidable ((x.rows s).labels[a.val] = true)))
    x.formula.decode x.formula.decisions x.start

theorem check_correct (x : GameInput) :
    x.check = true ↔ x.game.toModel.Satisfies x.formula.decode x.start :=
  FiniteCGS.check_correct ..

end GameInput

def encodeGame (x : GameInput) : Word :=
  positive.bits x.players ++ (positive.bits x.atoms ++ (positive.bits x.states ++
    ((index x.states.val).bits x.start ++
    (((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows ++
    putTree x.formula []))))

def readGame (w : Word) : Option (GameInput × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rows,e) ← ((rowBlock k.val p.val q.val).seq q.val).read d
  let (f,r) ← readTree k.val p.val e
  some (⟨k,p,q,s,rows,f⟩,r)

theorem readGame_iff (w : Word) (x : GameInput) (r : Word) :
    readGame w = some (x,r) ↔ w = encodeGame x ++ r := by
  constructor
  · simp only [readGame, bind, Option.bind_eq_some_iff]
    rintro ⟨⟨k,a⟩,hk,⟨p,b⟩,hp,⟨q,c⟩,hq,⟨s,d⟩,hs,⟨rows,e⟩,hr,⟨f,t⟩,hf,h⟩
    dsimp only at hp hq hs hr hf h
    cases h
    rw [(positive.exactRead ..).mp hk, (positive.exactRead ..).mp hp,
      (positive.exactRead ..).mp hq, ((index q.val).exactRead ..).mp hs,
      (((rowBlock k.val p.val q.val).seq q.val).exactRead ..).mp hr,
      (readTree_iff ..).mp hf]
    simp [encodeGame, ← putTree_append]
  · rintro rfl
    simp [encodeGame, readGame, roundTrip, ← putTree_append, readTree_putTree]

def decodeGame (w : Word) : Option GameInput :=
  match readGame w with
  | some (x, []) => some x
  | _ => none

theorem decodeGame_iff (w : Word) (x : GameInput) :
    decodeGame w = some x ↔ w = encodeGame x := by
  unfold decodeGame
  constructor
  · split
    · rename_i y h
      intro e
      cases e
      simpa using (readGame_iff ..).mp h
    · intro h; contradiction
  · rintro rfl
    rw [(readGame_iff (encodeGame x) x []).mpr (by simp)]

@[simp] theorem decodeGame_encode (x : GameInput) :
    decodeGame (encodeGame x) = some x := (decodeGame_iff ..).mpr rfl

theorem decodeGame_none_iff (w : Word) :
    decodeGame w = none ↔ ¬ ∃ x, w = encodeGame x := by
  simp only [← decodeGame_iff]
  cases decodeGame w <;> simp

theorem decodeGame_trailing (x : GameInput) (b : Bool) (r : Word) :
    decodeGame (encodeGame x ++ b :: r) = none := by
  unfold decodeGame
  rw [(readGame_iff _ x (b :: r)).mpr rfl]

/-- The explicit model-checking language rejects malformed words. -/
def modelCheck (w : Word) : Bool :=
  match decodeGame w with
  | none => false
  | some x => x.check

theorem modelCheck_iff (w : Word) :
    modelCheck w = true ↔ ∃ x, w = encodeGame x ∧
      x.game.toModel.Satisfies x.formula.decode x.start := by
  simp only [← GameInput.check_correct, ← decodeGame_iff]
  unfold modelCheck
  cases decodeGame w <;> simp

theorem modelCheck_encode (x : GameInput) :
    modelCheck (encodeGame x) = true ↔ x.game.toModel.Satisfies x.formula.decode x.start := by
  simp [modelCheck, GameInput.check_correct]

/-- Materialize any pointed finite table with decidable labels and formula
membership tests. The formula supplies a witness that the alphabet is nonempty. -/
def fromCGS (S : FiniteCGS k q p) (labels : ∀ s, DecidablePred (S.label s))
    (s : Fin q) (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) : GameInput where
  players := ⟨k,S.players_pos⟩
  atoms := ⟨p,Nat.zero_lt_of_lt f.baseAtom.isLt⟩
  states := ⟨q,Nat.zero_lt_of_lt s.isLt⟩
  start := s
  rows t := {
    labels := Vector.ofFn fun a => @decide (S.label t a) (labels t a)
    menus := fun i => ⟨S.moveCount t i,S.moves_pos t i⟩
    next := S.transition t }
  formula := InputFormula.encode f d

theorem fromCGS_game (S : FiniteCGS k q p) (labels : ∀ s, DecidablePred (S.label s))
    (s : Fin q) (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) :
    (fromCGS S labels s f d).game = S := by
  have lab : (fromCGS S labels s f d).game.label = S.label := by
    funext t a
    simp [GameInput.game, fromCGS]
  exact congrArg (fun L => FiniteCGS.mk S.players_pos L S.moveCount S.moves_pos S.transition) lab

theorem modelCheck_fromCGS (S : FiniteCGS k q p) (labels : ∀ s, DecidablePred (S.label s))
    (s : Fin q) (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) :
    modelCheck (encodeGame (fromCGS S labels s f d)) = true ↔ S.toModel.Satisfies f s := by
  rw [modelCheck_encode, fromCGS_game]
  change S.toModel.Satisfies (InputFormula.encode f d).decode s ↔ _
  rw [InputFormula.decode_encode]

theorem Block.seq_length {α : Type} (c : Block α) (n : Nat) (f : Fin n → α) :
    ((c.seq n).bits f).length =
      ((List.finRange n).map fun i => (c.bits (f i)).length).sum := by
  rw [seq_bits, List.length_flatMap]

def GameRow.size (x : GameRow k p q) : Nat :=
  p + ((List.finRange k).map fun i => (x.menus i).val + 1).sum +
    entries x.menus * indexWidth q

theorem GameRow.bits_length (x : GameRow k p q) : x.bits.length = x.size := by
  simp only [bits, size, List.length_append, Vector.length_toList, Block.seq_length,
    tableBlock_length]
  simp [positive, putHeader_length]

theorem encodeGame_length (x : GameInput) :
    (encodeGame x).length = x.players.val + 1 + (x.atoms.val + 1) + (x.states.val + 1) +
      indexWidth x.states.val + ((List.finRange x.states.val).map fun s => (x.rows s).size).sum +
      x.formula.payloadBits (indexWidth x.atoms.val) := by
  simp only [encodeGame, List.length_append, Block.seq_length, rowBlock, GameRow.bits_length,
    index, putIndex_length, putTree_length]
  simp [positive, putHeader_length, Nat.add_assoc]

end ATL.Encoding
