import ATL.Encoding.ListedRadixRegister
import ATL.Encoding.ListedProfileWitness

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

variable {k p q : Nat}

def digits (d : Menus k) :=
  ((List.finRange k).map fun i => visits (d i).val).sum

theorem digits_le (d : Menus k) : digits d ≤ 2*Listed.choices d := by
  unfold digits Listed.choices
  generalize List.finRange k = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (visits_le _) ih

theorem positive_sizes (d : Menus k) : k ≤ Listed.choices d := by
  have aux (xs : List (Fin k)) : xs.length ≤ (xs.map fun i => (d i).val).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      have := (d i).property
      omega
  simpa only [List.length_finRange,Listed.choices] using aux (List.finRange k)

/-- Two player counters. One measurement and two countdowns per menu.
Branch events cover the cursor, alternative iteration and header emission.
Retain one measured size per level. Menu scans belong to the old receipt. -/
def rowCharge (d : Menus k) :=
  2*visits k + 3*digits d + (2*Listed.choices d + 3*k + 1) + k

theorem row_ceiling (d : Menus k) : rowCharge d ≤ 8*Listed.choices d + 8*k+1 := by
  have := visits_le k
  have := digits_le d
  unfold rowCharge
  omega

theorem measured_sizes (r : Row k p q) (tag : Fin k → Log) :
    sizes (model r tag) = r.menus := by
  funext i
  apply Subtype.ext
  simp [sizes,inspect,model,measure_eq,Row.menus]

theorem row_counts (r : Row k p q) (tag : Fin k → Log) :
    let b := prepare (model r tag)
    b.product.levels = k ∧ b.alternatives = Listed.choices r.menus ∧
    b.headerBits = Listed.choices r.menus + k ∧ b.visits = b.headerBits := by
  obtain ⟨_,_,v,_,a,h,l⟩ := ready (model r tag)
  rw [measured_sizes] at a h
  refine ⟨l,a,h,?_⟩
  rw [h,v]
  have aux (xs : List (Fin k)) :
      (xs.map fun i => (inspect (model r tag) i).visits).sum =
        (xs.map fun i => (r.menus i).val).sum + xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      simp only [inspect,model,measure_eq,Row.menus]
      omega
  rw [aux,List.length_finRange]
  rfl

def sourceCharge (x : Source) := x.total fun s => rowCharge (x.rows s).menus

def ceiling (D H Q : Nat) := 8*D + 8*H + Q

theorem source_ceiling (x : Source) :
    sourceCharge x ≤ ceiling x.menuEntries (once (prefixOf x)) x.states.val := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => rowCharge (x.rows s).menus).sum ≤
        ceiling (ss.map fun s => Listed.choices (x.rows s).menus).sum
          (ss.length*x.players.val) ss.length := by
    induction ss with
    | nil => simp [ceiling]
    | cons s ss ih =>
      have := row_ceiling (x.rows s).menus
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ceiling] at ih ⊢
      omega
  simpa only [List.length_finRange,sourceCharge,Source.total,Source.menuEntries,once,prefixOf]
    using aux (List.finRange x.states.val)

theorem pairs_le_choices (x : Source) : once (prefixOf x) ≤ x.menuEntries := by
  have aux (ss : List (Fin x.states.val)) :
      ss.length*x.players.val ≤ (ss.map fun s => Listed.choices (x.rows s).menus).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (positive_sizes _) ih
  simpa only [List.length_finRange,Source.total,Source.menuEntries,once,prefixOf]
    using aux (List.finRange x.states.val)

theorem ceiling_bits (x : Source) :
    ceiling x.menuEntries (once (prefixOf x)) x.states.val ≤ 6*(encode x).length := by
  have h := pairs_le_choices x
  have p := Nat.mul_le_mul_left x.states.val x.atoms.property
  rw [Nat.mul_one] at p
  rw [Wire.length,Nat.mul_add x.states.val]
  change x.states.val*x.players.val ≤ _ at h
  unfold ceiling once prefixOf
  dsimp only
  omega

end ATL.Encoding.Listed.Wire.Pull.Radix
