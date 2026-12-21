import ATL.Encoding.ArrivalReferenceBits

/-! Address a row by the end of the preceding block. Generate its action
lists once and discard them after emitting the dictionary row. -/
namespace ATL.Encoding.Listed.Forward.Slices
open Wire.Pull.Path
variable {k p u : Nat}

structure Segment where
  bits : Word
  cells : Nat
  reads : Nat

def render (hp : 0 < p) (fallback : Fin u) (b : Nat) (r : Part k p) : Segment :=
  let cache := build r.menus
  let f := fun a : Fin k => (List.finRange (r.menus a).val).map fun i =>
    Cache.visit a.val i.val fallback b cache.items
  let rs := Field.pack ((List.finRange k).map f) (by simp)
  let data : Row k p u := {
    labels := r.labels
    moves := fun a => (rs a).map Prod.fst
    positive := by
      intro a
      have h : rs = f := Field.pack_map _
      rw [h]
      simpa [f] using (r.menus a).property }
  ⟨(Wire.row k p u hp).bits data, cache.cells,
    ((List.finRange k).map fun a => ((rs a).map Prod.snd).sum).sum⟩

def join (a b : Segment) : Segment :=
  ⟨a.bits ++ b.bits,a.cells+b.cells,a.reads+b.reads⟩

def rows (hp : 0 < p) (fallback : Fin u) : Nat → List (Part k p) → Segment
  | _, [] => ⟨[],0,0⟩
  | b, r::rs => join (render hp fallback b r) (rows hp fallback (b+entries r.menus) rs)

variable (x : GameInput)

def atState (s : State x) :=
  let v := Cache.batch x (Direct.first x) s
  Segment.mk ((Wire.row _ _ _ x.atoms.property).bits v.data) v.generated v.reads

theorem render_eq (s : State x) :
    render x.atoms.property (Direct.first x) (Direct.base x s) (strip (x.rows s)) =
      atState x s := rfl

def count (ss : List (State x)) := (ss.map fun t => entries (x.rows t).menus).sum

theorem offset (a : List (State x)) (s : State x) (b : List (State x))
    (e : List.finRange x.states.val = a ++ s::b) :
    Direct.base x s = x.states.val + count x a := by
  have eq : (List.finRange x.states.val)[a.length]? = some s := by rw [e]; simp
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp eq
  rw [List.getElem_finRange] at h
  have len : a.length = s.val := congrArg Fin.val h
  rw [Direct.base,e,← len,List.take_left]
  rfl

theorem traverse (ss prev : List (State x)) (e : List.finRange x.states.val = prev ++ ss) :
    rows x.atoms.property (Direct.first x) (x.states.val + count x prev)
        (ss.map fun t => strip (x.rows t)) =
      (ss.map (atState x)).foldr join ⟨[],0,0⟩ := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,rows,List.map_cons,List.foldr_cons]
    have h : x.states.val + count x prev + entries (strip (x.rows s)).menus =
        x.states.val + count x (prev ++ [s]) := by
      simp only [count,strip,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,Nat.add_zero,Nat.add_assoc]
    rw [h,ih (prev ++ [s]) (by simpa using e),← offset x prev s ss e,render_eq]

theorem complete :
    rows x.atoms.property (Direct.first x) x.states.val (parts x) =
      ((List.finRange x.states.val).map (atState x)).foldr join ⟨[],0,0⟩ :=
  traverse x _ [] rfl

end ATL.Encoding.Listed.Forward.Slices
