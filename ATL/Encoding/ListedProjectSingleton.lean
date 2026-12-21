import ATL.Encoding.ListedProjectDescent

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

open ATL.Complexity.IndexOrder

theorem inject {x y : Fin q} : code x = code y ↔ x = y := by
  constructor
  · intro h
    have := congrArg value h
    simp only [code,index] at this
    exact Fin.ext this
  · exact congrArg code

theorem allowed (xs : List (List (Fin q))) (u : Word) (ne : xs ≠ [])
    (h : u ∈ hits xs) : ∃ t : Fin q, code t = u := by
  have a := ((members ..).mp h).1
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have e : contains u x = true := (Bool.and_eq_true_iff.mp a).1
    obtain ⟨t,_,eq⟩ := List.any_eq_true.mp e
    exact ⟨t,of_decide_eq_true eq⟩

theorem matched (xs : List (List (Fin q))) (t : Fin q) :
    code t ∈ hits xs ↔ ∀ x ∈ xs, t ∈ x := by
  rw [hits,members]
  have e : word q t.val = code t := by
    apply ATL.Complexity.IndexOrder.unique
    · simp [word,Arithmetic.prepare_size,width]
    · rw [word_value _ (Nat.lt_of_lt_of_le t.isLt (indexWidth_fits q)),code,index]
  have a : ∃ i < 2^indexWidth q, word q i = code t :=
    ⟨_,Nat.lt_of_lt_of_le t.isLt (indexWidth_fits q),e⟩
  simp [a,common,contains,List.all_eq_true,List.any_eq_true,inject]

theorem singleton (xs : List (List (Fin q))) (ne : xs ≠ []) (t : Fin q) :
    hits xs = [code t] ↔ (resolve xs).1 = some t := by
  rw [resolve_iff]
  constructor
  · intro e u
    rw [← matched,e,List.mem_singleton,inject]
  · intro h
    have nd : (hits xs).Nodup := distinct _ _ (Nat.le_refl _)
    have mem : ∀ u, u ∈ hits xs ↔ u = code t := by
      intro u
      constructor
      · intro hu
        obtain ⟨s,rfl⟩ := allowed xs u ne hu
        exact inject.mpr ((h s).mp ((matched ..).mp hu))
      · rintro rfl
        exact (matched ..).mpr ((h t).mpr rfl)
    have p := List.perm_ext_iff_of_nodup nd (by simp : [code t].Nodup)
    exact List.perm_singleton.mp (p.mpr (by simpa using mem))

theorem grade (xs : List Word) (ok : Bool) :
    (close (tally ⟨ok,.zero⟩ xs)).valid = true ↔ ok = true ∧ ∃ t, xs = [t] := by
  have many (ys : List Word) : tally ⟨ok,.many⟩ ys = ⟨ok,.many⟩ := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  match xs with
  | [] => simp [tally,close]
  | [x] => simp [tally,hit,bump,close]
  | x::y::ys => simp [tally,hit,bump,close,many]

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
