import ATL.Encoding.ArrivalGateModelHalt

/-! A self-contained dictionary without a query. Its decoder reads the
entire model and returns exactly the caller's suffix. -/
namespace ATL.Encoding.Listed.Forward.Bare

structure Table where
  players : Block.Positive
  atoms : Block.Positive
  states : Block.Positive
  keys : Block.Positive
  start : Fin states.val
  ref : Fin states.val → Fin keys.val
  dict : Fin keys.val → Row players.val atoms.val states.val

def forget (d : Shared.Table) : Table :=
  ⟨d.players,d.atoms,d.states,d.keys,d.start,d.ref,d.dict⟩

def encode (d : Table) : Word :=
  Field.positive.bits d.players ++ Field.positive.bits d.atoms ++
  Field.positive.bits d.states ++ Field.positive.bits d.keys ++
  (Field.dest d.states.val).bits d.start ++ (Shared.refs d.states.val d.keys.val).bits d.ref ++
  (Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict

def read (w : Word) : Option (Table × Word) := do
  let (k,a) ← (Field.positive.run w).1
  let (p,b) ← (Field.positive.run a).1
  let (u,c) ← (Field.positive.run b).1
  let (q,d) ← (Field.positive.run c).1
  let (s,e) ← ((Field.dest u.val).run d).1
  let (r,f) ← ((Shared.refs u.val q.val).run e).1
  let (l,g) ← ((Shared.dictionary k p u q).run f).1
  some (⟨k,p,u,q,s,r,l⟩,g)

theorem read_iff (w : Word) (d : Table) (r : Word) :
    read w = some (d,r) ↔ w = encode d ++ r := by
  constructor
  · simp only [read,bind,Option.bind_eq_some_iff]
    rintro ⟨⟨k,a⟩,ha,⟨p,b⟩,hb,⟨u,c⟩,hc,⟨q,v⟩,hv,⟨s,e⟩,he,⟨l,f⟩,hf,⟨m,g⟩,hg,H⟩
    dsimp only at hb hc hv he hf hg H
    cases H
    rw [(Field.positive.exactRead ..).mp ha,(Field.positive.exactRead ..).mp hb,
      (Field.positive.exactRead ..).mp hc,(Field.positive.exactRead ..).mp hv,
      ((Field.dest _).exactRead ..).mp he,((Shared.refs ..).exactRead ..).mp hf,
      ((Shared.dictionary ..).exactRead ..).mp hg]
    simp only [encode,List.append_assoc]
  · rintro rfl
    simp only [read,encode,List.append_assoc,
      Field.roundTrip,bind,Option.bind_some]

theorem encoded (x : GameInput) : result x = encode (forget (Shared.pack x)) := by
  have g : result x ++ putTree x.formula [] = encode (forget (Shared.pack x)) ++ putTree x.formula [] := by
    rw [output]
    rfl
  exact List.append_cancel_right g

theorem read_result (x : GameInput) (v : Word) :
    read (result x ++ v) = some (forget (Shared.pack x),v) := by
  rw [read_iff,encoded]

end ATL.Encoding.Listed.Forward.Bare
