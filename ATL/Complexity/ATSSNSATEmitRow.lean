import ATL.Complexity.ATSSNSATEmitMenu

/-! Emit the two label bits and all counted menus of a row in
directory order. Only the concrete lists are traversed. The equality
with ordinal order is proved after erasing all counters. -/
namespace ATL.Complexity.ATSSNSAT.Emit
open Encoding ATSClauses.Emit
variable {m n p : Nat} (x : Instance m n p)

theorem agents_order : players m p =
    (List.finRange (players m p).length).map (directory x).agents.decode := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem states_order : states n p =
    (List.finRange (states n p).length).map (directory x).points.decode := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_finRange]
    rfl

/-- Each label tests at most three positions of an indexed clause.
Allow 32 operations per label for the three reads, bit comparisons,
loop control, state tags and writing the result. -/
def labels (s : State n p) : Tape :=
  ⟨[label x s 0,label x s 1],64,by change 2 ≤ 64; decide⟩

theorem labels_out (i : Place n p) :
    (labels x ((directory x).points.decode i)).out =
      ((directory x).row i).labels.toList := by
  change _ = (Vector.ofFn (label x ((directory x).points.decode i))).toList
  rw [Vector.toList_ofFn]
  rfl

/-- Player enumeration uses the same range, tag and append operations
as action enumeration. Its exact length is m+p+1. -/
def row (s : State n p) :=
  extra (32*(m+p+1)+8) (join (labels x s) (sweep (entry x s) (players m p)))

theorem row_out (i : Place n p) :
    (row x ((directory x).points.decode i)).out =
      (Listed.Wire.row (players m p).length 2 (states n p).length
        (by decide)).bits ((directory x).row i) := by
  let s := (directory x).points.decode i
  change (labels x s).out ++ (sweep (entry x s) (players m p)).out =
    ((directory x).row i).labels.toList ++ (List.finRange (players m p).length).flatMap
      (fun a => (Listed.Field.dest (states n p).length).list.list.bits
        (((directory x).row i).moves a))
  have h (f : Player m p → Word) :
      (players m p).flatMap f =
        (List.finRange (players m p).length).flatMap
          (fun a => f ((directory x).agents.decode a)) := by
    have := congrArg (fun l => l.flatMap f) (agents_order x)
    simpa only [List.flatMap_map,Function.comp_def] using this
  rw [show (labels x s).out = _ from labels_out x i,sweep_out,h]
  simp only [entry_out,menu,List.map_map,Function.comp_def]
  rfl

def rowCost (k d q w : Nat) := k*(2*menuCost d q w+40)+144

theorem row_bound (s : State n p) {k d q w : Nat} (hk : m+p+1 ≤ k)
    (hd : n+p+2 ≤ d) (hs : (8*n+3)*p ≤ q) (hw : indexWidth ((8*n+3)*p) ≤ w) :
    (row x s).cost ≤ rowCost k d q w := by
  have sw := sweep_bound (entry x s) (players m p)
    (fun a _ => entry_bound x s a (Nat.le_trans (actions_bound n a) hd) hs hw)
  rw [players_length] at sw
  have h := join_bound (labels x s) _ (Nat.le_refl _) sw
  have lim : (m+p+1)*(2*menuCost d q w+40)+144 ≤ rowCost k d q w :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
  apply Nat.le_trans _ lim
  simp only [row,extra,labels] at *
  rw [Nat.mul_add (m+p+1)] at h ⊢
  omega

end ATL.Complexity.ATSSNSAT.Emit
