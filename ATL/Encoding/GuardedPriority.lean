import ATL.Encoding.GuardedBoundary
import ATL.Encoding.GuardedCompression

/-! REP-005(2). A linear guard program with a large semantic
requirement on every explicit target. At the root each player may
pass or request a personal destination. The first request wins.
All other states walk down a chain to the marked root. A single
proposition suffices to distinguish every destination. -/
namespace ATL.Encoding.Guarded.Priority
open Compression
variable {k d : Nat}

abbrev Location (k d : Nat) := Fin (k*d+1)
abbrev Request (k d : Nat) := Fin k × Fin d

def options (k d : Nat) := (List.finRange k).flatMap fun a =>
  (List.finRange d).map fun v => (a,v)

theorem available (w : Request k d) : w ∈ options k d :=
  List.mem_flatMap.mpr ⟨w.1,List.mem_finRange _,List.mem_map.mpr ⟨w.2,List.mem_finRange _,rfl⟩⟩

theorem option_count (k d : Nat) : (options k d).length = k*d := by
  have v (xs : List (Fin k)) :
      (xs.flatMap fun a => (List.finRange d).map fun b => (a,b)).length = xs.length*d := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_finRange,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simpa only [options,List.length_finRange] using v (List.finRange k)

private theorem before (a : Fin k) (v : Fin d) {b : Nat} (h : a.val < b) :
    a.val*d + v.val < b*d := by
  have e := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at e
  omega

def tag (w : Request k d) : Location k d :=
  ⟨w.1.val*d + w.2.val + 1,Nat.succ_lt_succ (before _ _ w.1.isLt)⟩

theorem marked (w : Request k d) : tag w ≠ 0 := by
  intro e
  exact Nat.succ_ne_zero _ (congrArg Fin.val e)

theorem injective (v w : Request k d) (e : tag v = tag w) : v = w := by
  have z := Nat.succ.inj (congrArg Fin.val e)
  change v.1.val*d+v.2.val = w.1.val*d+w.2.val at z
  have h : v.1 = w.1 := by
    rcases Nat.lt_trichotomy v.1.val w.1.val with l | l | l
    · have := before v.1 v.2 l
      omega
    · exact Fin.ext l
    · have := before w.1 w.2 l
      omega
  rw [h] at z
  exact Prod.ext h (Fin.ext (Nat.add_left_cancel z))

def rule (w : Request k d) : Guard k × Location k d :=
  (.atom w.1 w.2.val,tag w)

def dispatch (k d : Nat) : Program k (k*d+1) := ⟨(options k d).map rule,0⟩

theorem dispatch_size (k d : Nat) : formulaSize (dispatch k d) = k*d+1 := by
  simp [formulaSize,dispatch,List.map_map,Function.comp_def,rule,Guard.size,
    List.map_const',List.sum_replicate_nat,option_count]

def previous (s : Location k d) : Location k d := ⟨s.val-1,by omega⟩

def row (s : Location k d) : Row k 1 (k*d+1) :=
  if s = 0 then ⟨#v[true],fun _ => ⟨d+1,Nat.succ_pos _⟩,dispatch k d⟩
  else ⟨#v[false],fun _ => ⟨1,by decide⟩,⟨[],previous s⟩⟩

def source (d : Nat) (hk : 0 < k) : Input :=
  ⟨⟨k,hk⟩,⟨1,by decide⟩,⟨k*d+1,Nat.succ_pos _⟩,0,row⟩

theorem size (d : Nat) (hk : 0 < k) :
    Boundary.implicitSize (source d hk) = 3*(k*d)+2 := by
  have e (i : Fin (k*d)) : formulaSize (row (d:=d) (k:=k) i.succ).program = 1 := by
    rw [row,if_neg (Fin.succ_ne_zero _)]
    rfl
  change k*d+1 + sum (fun s : Location k d => formulaSize (row s).program) = _
  rw [sum,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  have z : formulaSize (row (k:=k) (d:=d) 0).program = k*d+1 := by
    rw [row,if_pos rfl]
    exact dispatch_size _ _
  simp only [Function.comp_def,e,z,List.map_const',List.sum_replicate_nat,List.length_finRange,
    Nat.mul_one]
  omega

end ATL.Encoding.Guarded.Priority
