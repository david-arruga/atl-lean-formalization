import ATL.Encoding.ArrivalBitScan

/-! Replace the action-list visit in the slice writer with its unary
bit reader. The two counters now measure action payload written and read. -/
namespace ATL.Encoding.Listed.Forward.ActionBits
open Slices Wire.Pull.Path
variable {k p u : Nat}

def render (hp : 0 < p) (fallback : Fin u) (b : Nat) (r : Part k p) : Segment :=
  let cache := store r.menus
  let f := group r.menus fallback b cache
  let rs := Field.pack ((List.finRange k).map f) (by simp)
  let data : Row k p u := {
    labels := r.labels
    moves := fun a => (rs a).map Prod.fst
    positive := by
      intro a
      have h : rs = f := Field.pack_map _
      rw [h]
      simpa [f,group] using (r.menus a).property }
  ⟨(Wire.row k p u hp).bits data,size cache,
    ((List.finRange k).map fun a => ((rs a).map Prod.snd).sum).sum⟩

theorem same_row (hp : 0 < p) (fallback : Fin u) (b : Nat) (r : Part k p) :
    (render hp fallback b r).bits = (Slices.render hp fallback b r).bits := by
  simp only [render,Slices.render,Field.pack_map,group,store,List.map_map,Function.comp_def,
    (walk_eq ..).1]

theorem row_bound (hp : 0 < p) (fallback : Fin u) (b : Nat) (r : Part k p) :
    let t := render hp fallback b r
    t.cells ≤ entries r.menus * choices r.menus ∧
    t.reads ≤ choices r.menus * t.cells := by
  simp only [render,Field.pack_map]
  exact ⟨storage _,charge ..⟩

def rows (hp : 0 < p) (fallback : Fin u) : Nat → List (Part k p) → Segment
  | _, [] => ⟨[],0,0⟩
  | b, r::rs => join (render hp fallback b r) (rows hp fallback (b+entries r.menus) rs)

theorem same_rows (hp : 0 < p) (fallback : Fin u) (b : Nat) (rs : List (Part k p)) :
    (rows hp fallback b rs).bits = (Slices.rows hp fallback b rs).bits := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [rows,Slices.rows,join,same_row,ih]

theorem aggregate (hp : 0 < p) (fallback : Fin u) (b N : Nat) (rs : List (Part k p))
    (fit : ∀ r ∈ rs, choices r.menus ≤ N) :
    let t := rows hp fallback b rs
    t.cells ≤ (rs.map fun r => entries r.menus).sum*N ∧ t.reads ≤ N*t.cells := by
  induction rs generalizing b with
  | nil => simp [rows]
  | cons r rs ih =>
    have h := fit r (by simp)
    obtain ⟨a,c⟩ := row_bound hp fallback b r
    obtain ⟨l,m⟩ := ih (b+entries r.menus) (fun s hs => fit s (List.mem_cons_of_mem _ hs))
    simp only [rows,join,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
    exact ⟨Nat.add_le_add (Nat.le_trans a (Nat.mul_le_mul_left _ h)) l,
      Nat.add_le_add (Nat.le_trans c (Nat.mul_le_mul_right _ h)) m⟩

end ATL.Encoding.Listed.Forward.ActionBits
