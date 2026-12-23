import ATL.Encoding.ArrivalCommonMass

/-! Query-free codec. A zero outer length encodes a local reference in
one bit. The ordinary state directory still uses fixed-width keys. -/
namespace ATL.Encoding.Listed.Forward.Common
variable {k p u : Nat}

def field (k p u : Nat) (hp : 0 < p) : Field (Entry k p u) :=
  ((Field.labels p hp).pair ((Field.dest u).list.pair
    ((Field.dest u).list.list.directory k))).iso
    (fun e => (e.labels,e.targets,e.slots))
    (fun t => ⟨t.1,t.2.1,t.2.2⟩) (fun _ => rfl) (fun _ => rfl)

def directory (k p u q : Block.Positive) :=
  (field k.val p.val u.val p.property).directory q.val

def encode (d : Table) : Word :=
  Field.positive.bits d.players ++ Field.positive.bits d.atoms ++
  Field.positive.bits d.states ++ Field.positive.bits d.keys ++
  (Field.dest d.states.val).bits d.start ++ (Shared.refs d.states.val d.keys.val).bits d.ref ++
  (directory d.players d.atoms d.states d.keys).bits d.dict

def read (w : Word) : Option (Table × Word) := do
  let (k,a) ← (Field.positive.run w).1
  let (p,b) ← (Field.positive.run a).1
  let (u,c) ← (Field.positive.run b).1
  let (q,d) ← (Field.positive.run c).1
  let (s,e) ← ((Field.dest u.val).run d).1
  let (r,f) ← ((Shared.refs u.val q.val).run e).1
  let (l,g) ← ((directory k p u q).run f).1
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
      ((directory ..).exactRead ..).mp hg]
    simp only [encode,List.append_assoc]
  · rintro rfl
    simp only [read,encode,List.append_assoc,
      Field.roundTrip,bind,Option.bind_some]

theorem read_restore (g : Bare.Game) (w : Word) :
    (read (encode (compress (Bare.table g)) ++ w)).map (fun v => (restore v.1,v.2)) =
      some (Bare.table g,w) := by
  rw [(read_iff _ (compress (Bare.table g)) w).mpr rfl,Option.map_some]
  simp only [exact_table]

theorem slot_length (xs : List (List (Fin u))) :
    ((Field.dest u).list.list.bits xs).length =
      1 + 2*xs.length + mass xs*(1+indexWidth u) := by
  cases xs with
  | nil => change 1 = _; simp [mass]
  | cons a xs => exact Wire.menu_length ⟨a :: xs,by simp⟩

theorem entry_length (e : Entry k p u) (hp : 0 < p) :
    ((field k p u hp).bits e).length =
      p + 1 + k + 2*inlineCount e + stored e*(1+indexWidth u) := by
  have aux (l : List (Fin k)) :
      (l.flatMap fun a => (Field.dest u).list.list.bits (e.slots a)).length =
        l.length + 2*(l.map fun a => (e.slots a).length).sum +
          (l.map fun a => mass (e.slots a)).sum*(1+indexWidth u) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,slot_length,ih,List.length_cons,
        List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  change (e.labels.toList ++ ((Field.dest u).list.bits e.targets ++
    (List.finRange k).flatMap fun a => (Field.dest u).list.list.bits (e.slots a))).length = _
  rw [List.length_append,Vector.length_toList,List.length_append,Wire.proposal_length,
    aux,List.length_finRange,stored,Nat.add_mul]
  unfold inlineCount
  omega

def proposals (d : Table) :=
  ((List.finRange d.keys.val).map fun i => inlineCount (d.dict i)).sum

theorem dictionary_length (d : Table) :
    ((directory d.players d.atoms d.states d.keys).bits d.dict).length =
      d.keys.val*(d.atoms.val+1+d.players.val) + 2*proposals d +
      memberships d*(1+indexWidth d.states.val) := by
  unfold directory Field.directory proposals memberships
  dsimp only
  generalize he : List.finRange d.keys.val = l
  have hl := List.length_finRange (n := d.keys.val)
  rw [he] at hl
  conv => rhs; lhs; lhs; lhs; rw [← hl]
  clear hl he
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,entry_length,ih,List.length_cons,
      Nat.succ_mul l.length,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul (stored _)]
    omega

theorem length (d : Table) :
    (encode d).length = d.players.val + d.atoms.val + d.states.val + d.keys.val + 4 +
      indexWidth d.states.val + d.states.val * indexWidth d.keys.val +
      d.keys.val*(d.atoms.val+1+d.players.val) + 2*proposals d +
      memberships d*(1+indexWidth d.states.val) := by
  simp only [encode,List.length_append,Shared.ref_length,dictionary_length,
    Field.positive,Field.dest,Block.positive,Block.index,putHeader_length,putIndex_length,List.length_nil]
  omega

end ATL.Encoding.Listed.Forward.Common
