import ATL.Encoding.ArrivalWire

/-! A separate binary layout for sharing whole rows. Each state refers to
one dictionary row, including its labels. Expansion recovers the original
listed source. No external dictionary or resolver is assumed. -/
namespace ATL.Encoding.Listed.Forward.Shared

structure Table where
  players : Block.Positive
  atoms : Block.Positive
  states : Block.Positive
  keys : Block.Positive
  start : Fin states.val
  ref : Fin states.val → Fin keys.val
  dict : Fin keys.val → Row players.val atoms.val states.val
  formula : InputFormula players.val atoms.val

def expand (d : Table) : Source :=
  ⟨d.players,d.atoms,d.states,d.start,fun t => d.dict (d.ref t),d.formula⟩

def pack (x : GameInput) : Table :=
  ⟨x.players,x.atoms,(output x).states,x.states,(output x).start,project x,row x,x.formula⟩

theorem expansion (x : GameInput) : expand (pack x) = output x := rfl

def refs (u q : Nat) := (Field.dest q).directory u

def dictionary (k p u q : Block.Positive) :=
  (Wire.row k.val p.val u.val p.property).directory q.val

def encode (d : Table) : Word :=
  Field.positive.bits d.players ++ Field.positive.bits d.atoms ++
  Field.positive.bits d.states ++ Field.positive.bits d.keys ++
  (Field.dest d.states.val).bits d.start ++ (refs d.states.val d.keys.val).bits d.ref ++
  (dictionary d.players d.atoms d.states d.keys).bits d.dict ++ putTree d.formula []

def read (w : Word) : Option (Table × Word) := do
  let (k,a) ← (Field.positive.run w).1
  let (p,b) ← (Field.positive.run a).1
  let (u,c) ← (Field.positive.run b).1
  let (q,d) ← (Field.positive.run c).1
  let (s,e) ← ((Field.dest u.val).run d).1
  let (r,f) ← ((refs u.val q.val).run e).1
  let (l,g) ← ((dictionary k p u q).run f).1
  let (t,h) ← readTree k.val p.val g
  some (⟨k,p,u,q,s,r,l,t⟩,h)

theorem read_iff (w : Word) (d : Table) (r : Word) :
    read w = some (d,r) ↔ w = encode d ++ r := by
  constructor
  · simp only [read,bind,Option.bind_eq_some_iff]
    rintro ⟨⟨k,a⟩,ha,⟨p,b⟩,hb,⟨u,c⟩,hc,⟨q,v⟩,hv,⟨s,e⟩,he,⟨l,f⟩,hf,⟨m,g⟩,hg,⟨t,h⟩,ht,H⟩
    dsimp only at hb hc hv he hf hg ht H
    cases H
    rw [(Field.positive.exactRead ..).mp ha,(Field.positive.exactRead ..).mp hb,
      (Field.positive.exactRead ..).mp hc,(Field.positive.exactRead ..).mp hv,
      ((Field.dest _).exactRead ..).mp he,((refs ..).exactRead ..).mp hf,
      ((dictionary ..).exactRead ..).mp hg,(readTree_iff ..).mp ht]
    simp only [encode,List.append_assoc,← putTree_append,List.nil_append]
  · rintro rfl
    simp only [read,encode,List.append_assoc,← putTree_append,List.nil_append,
      Field.roundTrip,bind,Option.bind_some,readTree_putTree]

def decode (w : Word) : Option Table :=
  match read w with
  | some (d,[]) => some d
  | _ => none

theorem decode_iff (w : Word) (d : Table) : decode w = some d ↔ w = encode d := by
  unfold decode
  constructor
  · split
    · rename_i h
      intro e
      cases e
      simpa using (read_iff ..).mp h
    · simp
  · rintro rfl
    rw [(read_iff (encode d) d []).mpr (by simp)]

def write (w : Word) := (decodeGame w).map fun x => encode (pack x)

theorem recovered (w : Word) :
    ((write w).bind decode).map expand = (decodeGame w).map output := by
  unfold write
  cases decodeGame w with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some,(decode_iff _ (pack x)).mpr rfl,expansion]

end ATL.Encoding.Listed.Forward.Shared
