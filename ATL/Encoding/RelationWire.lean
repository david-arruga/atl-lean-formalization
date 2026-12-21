import ATL.Encoding.RelationPrice
import ATL.Encoding.ListedLength

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


open ScanCost

/-- Two pointed model bodies share one signature. The comparison mode
is an external parameter. There is one coalition mask and no formula. -/
structure Instance where
  left : Wire.Frame
  mask : Vector Bool left.players.val
  states : Block.Positive
  point : Fin states.val
  rows : Fin states.val → Row left.players.val left.atoms.val states.val

def pair : Field Instance where
  bits z := Wire.frame.bits z.left ++
    ((Field.labels _ z.left.players.property).bits z.mask ++
    (Field.positive.bits z.states ++ ((Field.dest z.states.val).bits z.point ++
    (Wire.rows z.left.players z.left.atoms z.states).bits z.rows)))
  run w :=
    step (Wire.frame.run w) fun x a =>
    step ((Field.labels _ x.players.property).run a) fun m b =>
    step (Field.positive.run b) fun r c =>
    step ((Field.dest r.val).run c) fun t d =>
    step ((Wire.rows x.players x.atoms r).run d) fun rs => success ⟨x,m,r,t,rs⟩
  bounded w :=
    compose (Wire.frame.bounded w) fun x a =>
    compose ((Field.labels _ x.players.property).bounded a) fun _ b =>
    compose (Field.positive.bounded b) fun r c =>
    compose ((Field.dest r.val).bounded c) fun _ d =>
    compose ((Wire.rows x.players x.atoms r).bounded d) fun _ _ => success_bound ..
  exactRead w z r := by
    simp only [erase,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨x,a⟩,hx,⟨m,b⟩,hm,⟨q,c⟩,hq,⟨t,d⟩,ht,⟨rs,e⟩,hr,h⟩
      dsimp only at hm hq ht hr h
      cases h
      rw [(Wire.frame.exactRead ..).mp hx, ((Field.labels ..).exactRead ..).mp hm,
        (Field.positive.exactRead ..).mp hq, ((Field.dest _).exactRead ..).mp ht,
        ((Wire.rows ..).exactRead ..).mp hr]
      simp only [List.append_assoc]
    · rintro rfl
      simp only [List.append_assoc]
      exact ⟨(_,_),Wire.frame.roundTrip ..,(_,_),(Field.labels ..).roundTrip ..,
        (_,_),Field.positive.roundTrip ..,(_,_),(Field.dest _).roundTrip ..,
        (_,_),(Wire.rows ..).roundTrip ..,rfl⟩

def decode (w : Word) : Option Instance :=
  match (pair.run w).1 with
  | some (z,[]) => some z
  | _ => none

theorem decoded (w : Word) (z : Instance) :
    decode w = some z ↔ w = pair.bits z := by
  unfold decode
  constructor
  · split
    · rename_i h
      intro e
      cases e
      simpa using (pair.exactRead ..).mp h
    · simp
  · rintro rfl
    rw [(pair.exactRead _ z []).mpr (by simp)]

theorem attempts (w : Word) : (pair.run w).2 ≤ w.length+1 :=
  ScanCost.total (pair.bounded w)

theorem prefix_free (x y : Instance) (r : Word) (h : pair.bits x ++ r = pair.bits y) :
    x = y ∧ r = [] := by
  have a := pair.roundTrip x r
  rw [h,(pair.exactRead _ y []).mpr (by simp)] at a
  simpa using a.symm

end ATL.Encoding.Listed.Relation
