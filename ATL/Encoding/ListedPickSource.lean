import ATL.Encoding.ListedPickMirror

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Schedule
variable {k p q : Nat}

theorem surplus (r : Row k p q) (tag : Fin k → Log) (N : Nat)
    (h : entries r.menus ≤ N) :
    2*row (model r tag) ≤ N*(7*(Listed.choices r.menus-k)) + 4*(entries r.menus*k) := by
  have le := paired_row r tag
  have e : 7*Listed.choices r.menus = 7*(Listed.choices r.menus-k) + 7*k := by
    have := Radix.positive_sizes r.menus
    omega
  rw [e,Nat.mul_add,Nat.mul_left_comm (entries r.menus) 7 k,
    Nat.mul_left_comm (entries r.menus) 3 k] at le
  have := Nat.mul_le_mul_right (7*(Listed.choices r.menus-k)) h
  omega

def source (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :=
  x.total fun s => row (model (x.rows s) (tags s))

theorem aggregate (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log)
    (N : Nat) (h : ∀ s, entries (x.rows s).menus ≤ N) :
    2*source x tags ≤ N*(7*(x.menuEntries - once (prefixOf x))) +
      4*Path.projections .cursor x := by
  let k := x.players.val
  let d := fun s => Listed.choices (x.rows s).menus
  have aux (ss : List (Fin x.states.val)) :
      ss.length*k ≤ (ss.map d).sum ∧
      2*(ss.map fun s => row (model (x.rows s) (tags s))).sum ≤
        N*(7*((ss.map d).sum - ss.length*k)) +
          4*(ss.map fun s => entries (x.rows s).menus * k).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have a : k ≤ d s := Radix.positive_sizes _
      have b := surplus (x.rows s) (tags s) N (h s)
      change 2*_ ≤ N*(7*(d s-k)) + 4*(entries (x.rows s).menus*k) at b
      obtain ⟨le,small⟩ := ih
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ss.length]
      constructor
      · omega
      · rw [show d s + (ss.map d).sum - (ss.length*k+k) =
          (d s-k) + ((ss.map d).sum - ss.length*k) by omega,Nat.mul_add 7,Nat.mul_add N]
        omega
  have e := (aux (List.finRange x.states.val)).2
  rw [List.length_finRange] at e
  exact e

theorem projection_limit (x : Source) (s : Fin x.states.val) :
    entries (x.rows s).menus ≤ Path.projections .cursor x := by
  apply Nat.le_trans _ (GameBounds.one_le_sum _
    (fun i => entries (x.rows i).menus * x.players.val) (List.mem_finRange s))
  exact Nat.le_mul_of_pos_right _ x.players.property

theorem envelope (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log)
    (N : Nat) (h : ∀ s, entries (x.rows s).menus ≤ N) :
    source x tags ≤ N*(7*x.menuEntries)/2 := by
  have aux (ss : List (Fin x.states.val)) :
      2*(ss.map fun s => row (model (x.rows s) (tags s))).sum ≤
        N*(7*(ss.map fun s => Listed.choices (x.rows s).menus).sum) := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have a := paired_row (x.rows s) (tags s)
      have := Nat.mul_le_mul_right (7*Listed.choices (x.rows s).menus) (h s)
      simp only [List.map_cons,List.sum_cons,Nat.mul_add 7,Nat.mul_add N]
      omega
  apply Nat.le_div_iff_mul_le (by decide) |>.mpr
  rw [Nat.mul_comm]
  exact aux _

theorem valid (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) (ok : x.Valid) :
    source x tags ≤ 2^((encode x).length/4)*(7*((encode x).length/4))/2 := by
  apply Nat.le_trans (envelope x tags _ (fun s => Nat.le_trans (entries_bound _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (x.local_choices s) (menus_quarter x ok)))))
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (menus_quarter x ok)))

end ATL.Encoding.Listed.Wire.Pull.Selection
