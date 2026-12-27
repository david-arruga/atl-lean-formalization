import ATL.Complexity.ImplicitField

/-! The ordered guarded format shares the frame header and formula
grammar of Listed.Wire. Every row has positive menus and an ordered
list followed by a compulsory fallback. No validity oracle is needed. -/
namespace ATL.Complexity.Implicit.Wire
open Encoding Guarded Listed ScanCost

structure Query extends Guarded.Input where
  formula : InputFormula players.val atoms.val

def rows (k p q : Block.Positive) := (row k.val p.val q.val p.property).directory q.val

def frame : Field Guarded.Input where
  bits x := Field.positive.bits x.players ++ (Field.positive.bits x.atoms ++
    (Field.positive.bits x.states ++ ((Field.dest x.states.val).bits x.start ++
    (rows x.players x.atoms x.states).bits x.rows)))
  run w :=
    step (Field.positive.run w) fun k a =>
    step (Field.positive.run a) fun p b =>
    step (Field.positive.run b) fun q c =>
    step ((Field.dest q.val).run c) fun s d =>
    step ((rows k p q).run d) fun rs => success ⟨k,p,q,s,rs⟩
  bounded w :=
    compose (Field.positive.bounded w) fun k a =>
    compose (Field.positive.bounded a) fun p b =>
    compose (Field.positive.bounded b) fun q c =>
    compose ((Field.dest q.val).bounded c) fun s d =>
    compose ((rows k p q).bounded d) fun _ _ => success_bound ..
  exactRead w x r := by
    simp only [erase, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨k,a⟩,hk,⟨p,b⟩,hp,⟨q,c⟩,hq,⟨s,d⟩,hs,⟨rs,e⟩,hr,h⟩
      dsimp only at hp hq hs hr h
      cases h
      rw [(Field.positive.exactRead ..).mp hk, (Field.positive.exactRead ..).mp hp,
        (Field.positive.exactRead ..).mp hq, ((Field.dest _).exactRead ..).mp hs,
        ((rows k p q).exactRead ..).mp hr]
      simp only [List.append_assoc]
    · rintro rfl
      simp only [List.append_assoc]
      exact ⟨(_,_), Field.positive.roundTrip .., (_,_), Field.positive.roundTrip ..,
        (_,_), Field.positive.roundTrip .., (_,_), (Field.dest _).roundTrip ..,
        (_,_), (rows ..).roundTrip .., rfl⟩

def encode (x : Query) : Word := frame.bits (x.toInput) ++ putTree x.formula []

def read (w : Word) : Option (Query × Word) := do
  let (x,u) ← (frame.run w).1
  let (f,r) ← readTree x.players.val x.atoms.val u
  some (⟨x,f⟩,r)

theorem read_iff (w : Word) (x : Query) (r : Word) :
    read w = some (x,r) ↔ w = encode x ++ r := by
  constructor
  · simp only [read, bind, Option.bind_eq_some_iff]
    rintro ⟨⟨g,u⟩,hg,⟨f,t⟩,hf,h⟩
    dsimp only at hf h
    cases h
    rw [(frame.exactRead ..).mp hg, (readTree_iff ..).mp hf]
    simp only [encode, List.append_assoc, ← putTree_append, List.nil_append]
  · rintro rfl
    simp only [read, encode, List.append_assoc, ← putTree_append, List.nil_append,
      Field.roundTrip, bind, Option.bind_some, readTree_putTree]

def decode (w : Word) : Option Query :=
  match read w with
  | some (x,[]) => some x
  | _ => none

theorem decode_iff (w : Word) (x : Query) :
    decode w = some x ↔ w = encode x := by
  unfold decode
  constructor
  · split
    · rename_i h
      intro e
      cases e
      simpa using (read_iff ..).mp h
    · simp
  · rintro rfl
    rw [(read_iff (encode x) x []).mpr (by simp)]

@[simp] theorem roundTrip (x : Query) : decode (encode x) = some x :=
  (decode_iff ..).mpr rfl

theorem prefix_free {x y : Query} {tail : Word} (h : encode x ++ tail = encode y) :
    x = y ∧ tail = [] := by
  have a := (read_iff _ x tail).mpr rfl
  rw [h, (read_iff (encode y) y []).mpr (by simp)] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

theorem trailing (x : Query) (b : Bool) (tail : Word) :
    decode (encode x ++ b :: tail) = none := by
  cases h : decode _ with
  | none => rfl
  | some y => exact (List.cons_ne_nil _ _ (prefix_free ((decode_iff ..).mp h)).2).elim

theorem truncated (x : Query) (w : Word) (b : Bool) (tail : Word)
    (h : w ++ b :: tail = encode x) : decode w = none := by
  cases hw : decode w with
  | none => rfl
  | some y =>
    rw [(decode_iff ..).mp hw] at h
    exact (List.cons_ne_nil _ _ (prefix_free h).2).elim

end ATL.Complexity.Implicit.Wire
