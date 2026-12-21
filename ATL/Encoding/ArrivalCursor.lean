import ATL.Encoding.ArrivalEvents

/-! Coordinate reads on explicit action lists. Even a failed comparison
visits the requested position. The table of destinations is still typed. -/
namespace ATL.Encoding.Listed.Forward.Cache
open Wire.Pull.Path
variable {k n : Nat} {d : Menus k}

/-- Recover an action vector for calling the typed transition function.
The fallback is unreachable on the profile generator's image. -/
def vector (m : Menus k) (js : Spine) : Joint m :=
  let v := js.toArray
  fun a =>
    let i := v[a.val]?.getD 0
    if h : i < (m a).val then ⟨i,h⟩ else ⟨0,(m a).property⟩

theorem vector_eq (j : Joint d) : vector d (encodeJoint j) = j := by
  funext a
  have h : (encodeJoint j)[a.val]? = some (j a).val := by
    have e := lookup j a
    rw [seek_eq] at e
    exact congrArg Prod.fst e
  simp [vector,h,(j a).isLt]

def visit (a i : Nat) (fallback : Fin n) : Nat → List Spine → List (Fin n) × Nat
  | _, [] => ([],0)
  | b, l::ls =>
    let r := visit a i fallback (b+1) ls
    let j := seek l a
    let t := if h : b < n then (⟨b,h⟩ : Fin n) else fallback
    (if j.1 == some i then t::r.1 else r.1,j.2+r.2)

theorem visit_eq (a : Fin k) (i : Fin (d a).val) (fallback : Fin n)
    (b : Nat) (js : List (Joint d)) :
    visit a.val i.val fallback b (js.map encodeJoint) =
      ((Direct.scan (fun j : Joint d => decide (j a = i)) fallback b js).1,
        js.length*(a.val+1)) := by
  induction js generalizing b with
  | nil => simp [visit,Direct.scan]
  | cons j js ih =>
    rw [List.map_cons,visit,lookup,ih,Direct.scan,List.length_cons,Nat.succ_mul,Nat.add_comm (js.length * _)]
    by_cases h : j a = i
    · simp [h]
    · have ne : (j a).val ≠ i.val := fun e => h (Fin.ext e)
      simp [h,ne]

theorem cells (m : Menus k) : (build m).cells ≤ (k+1)*entries m := by
  rw [(build_eq m).2.1,Wire.Pull.Schedule.generate_eq,← GameBounds.product_eq]
  exact (ProfileCost.bound _ _ (fun a => (m a).property)
    (fun a => Nat.le_of_eq List.length_finRange)).2

end ATL.Encoding.Listed.Forward.Cache
