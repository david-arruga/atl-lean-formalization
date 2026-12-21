import ATL.Encoding.ArrivalOffset

/-! Scan one row in canonical order with a consecutive address counter.
The second component counts tested profiles, including misses. -/
namespace ATL.Encoding.Listed.Forward.Direct
variable {α : Type} {n : Nat}

def scan (test : α → Bool) (fallback : Fin n) : Nat → List α → List (Fin n) × Nat
  | _, [] => ([],0)
  | b, j::js =>
    let tail := scan test fallback (b+1) js
    let i := if h : b < n then (⟨b,h⟩ : Fin n) else fallback
    (if test j then i::tail.1 else tail.1,tail.2+1)

theorem scanned (test : α → Bool) (fallback : Fin n) (b : Nat) (js : List α)
    (idOf : α → Fin n) (ok : ∀ i j, js[i]? = some j → (idOf j).val = b+i) :
    scan test fallback b js = ((js.filter test).map idOf,js.length) := by
  induction js generalizing b with
  | nil => rfl
  | cons j js ih =>
    have e : (idOf j).val = b := ok 0 j rfl
    have h : b < n := e ▸ (idOf j).isLt
    have first : (⟨b,h⟩ : Fin n) = idOf j := Fin.ext e.symm
    have rest : ∀ i l, js[i]? = some l → (idOf l).val = b+1+i := by
      intro i l hl
      rw [ok (i+1) l hl]
      omega
    rw [scan,ih _ rest]
    simp only [dif_pos h,first,List.filter_cons,List.length_cons]
    split <;> rfl

private theorem unique_index (l : List α) (nd : l.Nodup) {i j : Nat} {a : α}
    (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  classical
  obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨q,e⟩ := List.getElem?_eq_some_iff.mp hj
  rw [← nd.idxOf_getElem i p,← e,nd.idxOf_getElem j q]

variable (x : GameInput)

def first : Id x :=
  ⟨x.start.val, by
    rw [x.game.length_copies]
    exact Nat.lt_of_lt_of_le x.start.isLt (Nat.le_add_right ..)⟩

theorem first_eq : first x = (output x).start := Fin.ext (initial x x.start).symm

def cell (s : State x) (a : Player x) (i : Act x s a) :=
  scan (fun j : Joint (x.rows s).menus => decide ((show Act x s a from j a) = i))
    (first x) (base x s) (fullProfiles (x.rows s).menus)

theorem cell_eq (s : State x) (a : Player x) (i : Act x s a) :
    cell x s a i = (proposal x s a i,entries (x.rows s).menus) := by
  have h := scanned (fun j : Joint (x.rows s).menus => decide ((show Act x s a from j a) = i))
    (first x) (base x s) (fullProfiles (x.rows s).menus)
    (fun j => x.game.number (.hit s j)) (by
      intro l j hj
      rw [hit,unique_index _ (fullProfiles_nodup _) hj (ProfileRank.at_rank _ j)])
  rw [fullProfiles_length] at h
  exact h

end ATL.Encoding.Listed.Forward.Direct
