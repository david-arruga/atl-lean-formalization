import ATL.Encoding.RelationPreparation

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (mask : Fin k.val → Bool)

structure Setup (q p : Nat) where
  data : Table q p
  ok : Bool
  events : Nat

def setup : Setup q p.val :=
  let rows := Vector.ofFn (batch X mask)
  let reports := (source X).reports
  let data : Table q p.val :=
    ⟨Vector.ofFn fun s => (X.rows s).labels,Vector.ofFn fun s => strip rows[s.val].1⟩
  let work := (source X).profileCells + (reports.map Row.Report.inspections).sum +
    sum (fun s : Fin q => rows[s.val].2) + sum (fun s : Fin q => bill rows[s.val].1)
  ⟨data,reports.all Row.Report.ok,work⟩

theorem data_eq : (setup X mask).data = table X mask := by
  simp only [setup,table,prepare,Vector.getElem_ofFn,batch_eq]
  congr 1
  apply congrArg
  funext s
  apply Vector.ext
  intro i hi
  simp [source,Source.target,Row.compiled,GameInput.game]
  apply Bool.eq_iff_iff.mpr
  exact (decide_eq_true_iff).symm

theorem ok_eq : (setup X mask).ok = accepted X := rfl

theorem breakdown :
    (setup X mask).events =
      (source X).profileCells + (source X).inspections +
      sum (fun s => (batch X mask s).2) + sum (fun s => bill (batch X mask s).1) := by
  simp [setup,Vector.getElem_ofFn,Source.inspections]

def per (B : Nat) := B+B+1+(B*(B+2*B+2)+1)

variable {B : Nat}

theorem per_le (h : Fits X B) (s : Fin q) : (X.rows s).perProfile ≤ per B := by
  have a : choices (X.rows s).menus ≤ B := Nat.le_trans ((source X).local_choices s) h.menus
  have b : (X.rows s).weight ≤ B := Nat.le_trans ((source X).local_weight s) h.members
  have c := h.players
  have d := Nat.mul_le_mul h.states
    (show (X.rows s).weight + 2*k.val + 2 ≤ B+2*B+2 by omega)
  unfold Row.perProfile per
  omega

theorem evaluations (h : Fits X B) :
    (source X).inspections ≤ q*(B^k.val*per B) ∧
    sum (fun s => bill (batch X mask s).1) ≤ q*(B^k.val*per B) := by
  have bound (s) := Nat.mul_le_mul (row_le X s B h.menus) (per_le X h s)
  constructor
  · unfold Source.inspections Source.reports
    rw [List.map_map]
    apply (source X).total_le
    intro s
    have e := (X.rows s).emit_bound (fullProfiles (X.rows s).menus)
    rw [fullProfiles_length] at e
    exact Nat.le_trans e (bound s)
  · change (source X).total _ ≤ _
    exact (source X).total_le _ _ fun s => Nat.le_trans (batch_bound X mask s) (bound s)

def allowance (k B : Nat) :=
  B*((B+1)*B^k) + B*(B^k*per B) + 2*(B+1)*(B*B^k) + B*(B^k*per B)

theorem setup_le (h : Fits X B) : (setup X mask).events ≤ allowance k.val B := by
  obtain ⟨a,b⟩ := evaluations X mask h
  have prof : (source X).profileCells ≤ q*((k.val+1)*B^k.val) :=
    (source X).total_le _ _ fun s => Nat.le_trans (X.rows s).build_bound
      (Nat.mul_le_mul_left _ (row_le X s B h.menus))
  have m := Nat.mul_le_mul_right (B^k.val*per B) h.states
  have y := Nat.add_le_add_right h.players 1
  rw [breakdown]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans prof (Nat.mul_le_mul h.states (Nat.mul_le_mul_right _ y))) (Nat.le_trans a m))
    (Nat.le_trans (batch_cells X mask) (Nat.mul_le_mul (Nat.mul_le_mul_left _ y)
      (Nat.le_trans (count_le X B h.menus) (Nat.mul_le_mul_right _ h.states)))))
    (Nat.le_trans b m)

end ATL.Encoding.Listed.Relation
