import ATL.Encoding.ListedFields

/-! Source layout for listed games. A menu must contain a proposal.
A proposal may be empty or contain duplicate destinations. Singleton
validation is a separate semantic pass. -/
namespace ATL.Encoding.Listed
open ScanCost
namespace Wire

abbrev Menu (q : Nat) := {xs : List (List (Fin q)) // 0 < xs.length}

def menu (q : Nat) : Field (Menu q) where
  bits m := (Field.dest q).list.list.bits m.val
  run w := step ((Field.dest q).list.list.run w) fun xs r =>
    if h : 0 < xs.length then success ⟨xs,h⟩ r else reject
  bounded w := by
    apply compose ((Field.dest q).list.list.bounded w)
    intro xs r
    split
    · exact success_bound ..
    · exact reject_bound _
  exactRead w m r := by
    rw [erase, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨xs,u⟩,hx,he⟩
      dsimp only at he
      split at he
      · cases he
        exact ((Field.dest q).list.list.exactRead ..).mp hx
      · contradiction
    · rintro rfl
      refine ⟨(m.val,r), (Field.dest q).list.list.roundTrip .., ?_⟩
      simp [m.property, success]

def row (k p q : Nat) (hp : 0 < p) : Field (Row k p q) :=
  ((Field.labels p hp).pair ((menu q).directory k)).iso
    (fun r => (r.labels, fun a => ⟨r.moves a, r.positive a⟩))
    (fun v => ⟨v.1, fun a => (v.2 a).val, fun a => (v.2 a).property⟩)
    (fun _ => rfl) (fun _ => rfl)

structure Frame where
  players : Block.Positive
  atoms : Block.Positive
  states : Block.Positive
  start : Fin states.val
  rows : Fin states.val → Row players.val atoms.val states.val

def rows (k p q : Block.Positive) := (row k.val p.val q.val p.property).directory q.val

def frame : Field Frame where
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

def prefixOf (x : Source) : Frame := ⟨x.players,x.atoms,x.states,x.start,x.rows⟩

def encode (x : Source) : Word := frame.bits (prefixOf x) ++ putTree x.formula []

def read (w : Word) : Option (Source × Word) := do
  let (x,u) ← (frame.run w).1
  let (f,r) ← readTree x.players.val x.atoms.val u
  some (⟨x.players,x.atoms,x.states,x.start,x.rows,f⟩,r)

theorem read_iff (w : Word) (x : Source) (r : Word) :
    read w = some (x,r) ↔ w = encode x ++ r := by
  constructor
  · simp only [read, bind, Option.bind_eq_some_iff]
    rintro ⟨⟨g,u⟩,hg,⟨f,t⟩,hf,h⟩
    dsimp only at hf h
    cases h
    rw [(frame.exactRead ..).mp hg, (readTree_iff ..).mp hf]
    simp only [encode, List.append_assoc, ← putTree_append, List.nil_append]
    rfl
  · rintro rfl
    simp only [read, encode, List.append_assoc, ← putTree_append, List.nil_append,
      Field.roundTrip, bind, Option.bind_some, prefixOf, readTree_putTree]

def decode (w : Word) : Option Source :=
  match read w with
  | some (x,[]) => some x
  | _ => none

theorem decode_iff (w : Word) (x : Source) :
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

@[simp] theorem roundTrip (x : Source) : decode (encode x) = some x :=
  (decode_iff ..).mpr rfl

theorem prefix_free {x y : Source} {tail : Word} (h : encode x ++ tail = encode y) :
    x = y ∧ tail = [] := by
  have a := (read_iff _ x tail).mpr rfl
  rw [h, (read_iff (encode y) y []).mpr (by simp)] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

theorem trailing (x : Source) (b : Bool) (tail : Word) :
    decode (encode x ++ b :: tail) = none := by
  cases h : decode _ with
  | none => rfl
  | some y => exact (List.cons_ne_nil _ _ (prefix_free ((decode_iff ..).mp h)).2).elim

theorem truncated (x : Source) (w : Word) (b : Bool) (tail : Word)
    (h : w ++ b :: tail = encode x) : decode w = none := by
  cases hw : decode w with
  | none => rfl
  | some y =>
    rw [(decode_iff ..).mp hw] at h
    exact (List.cons_ne_nil _ _ (prefix_free h).2).elim

end Wire
end ATL.Encoding.Listed
