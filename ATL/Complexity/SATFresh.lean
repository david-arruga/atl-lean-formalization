import ATL.Complexity.SATEarlier

/-! First-occurrence test for original subtrees. Start and finish on
the selected mark with both auxiliary tracks clear. -/
namespace ATL.Complexity.SATFresh
open SATPins SATTracks SATTrial SATEarlier DecisionLink DecisionSeq Encoding TickPath

def home : Machine 2 alphabet where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z := if has .left z then ⟨1,z,.stay⟩ else ⟨0,z,.right⟩

abbrev releasePin := keep (follow home (write .left false .stay))
abbrev machine := follow (keep (write .left true .stay))
  (BooleanLink.machine (fun b _ => b) SATEarlier.machine releasePin)

def clean (s : Tape 21) := box empty empty s
def budget (n : Nat) := 1 + ((n+1)*SATEarlier.cost n + (n+5))

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

def prior (i : Nat) := (SATIndex.positions x).reverse.filter fun j => decide (j < i)
def fresh (i : Nat) := (prior x i).all (different x i)

theorem pending (i : Nat) (le : i ≤ B) :
    RemainingMarks.Pending s i (prior x i) := by
  have a := SATMarks.pending x
  refine ⟨a.stop,fun k l u => a.dense k l (by omega),?_,?_,a.ordered.filter _⟩
  · intro k l u
    rw [a.exactMarks k l (by omega)]
    simp only [prior,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨j,⟨h,by omega⟩,rfl⟩
    · rintro ⟨j,⟨h,_⟩,e⟩
      exact ⟨j,h,e⟩
  · intro j h
    exact of_decide_eq_true (List.mem_filter.mp h).2

theorem first_iff (i : Nat) :
    fresh x i = true ↔ ∀ j ∈ SATIndex.positions x, j < i → item x i ≠ item x j := by
  simp [fresh,prior,List.all_eq_true,different]
  grind

theorem returnTo (i : Nat) (l : Int) (le : l ≤ i) :
    Call releasePin l (bank x i) ((i-l).toNat+1+1) true i (clean s) := by
  let v := store (anchor i) s
  have sweep (n : Nat) (h : l+n ≤ i) :
      Path home ⟨0,l,v⟩ n ⟨0,l+n,v⟩ := by
    induction n with
    | zero => simp; exact .refl _
    | succ n ih =>
      have miss : has .left (v (l+n)) = false := by
        simp only [v,has,SATPins.get,store,TrackProduct.tape,TrackProduct.unpack,tags,roundtrip,
          flags,anchor,update,ite_true]
        by_cases nonneg : 0 ≤ l+n
        · have ne : i ≠ (l+n).toNat := by omega
          simp [ne]
        · simp [nonneg]
      have one : Path home ⟨0,l+n,v⟩ 1 ⟨0,l+n+1,v⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by simp [home,miss])
      rw [show l+((n+1 : Nat) : Int) = l+n+1 by omega]
      exact join (ih (by omega)) one
  have back := sweep (i-l).toNat (by omega)
  rw [show l+((i-l).toNat : Int) = i by omega] at back
  have last : Path home ⟨0,i,v⟩ 1 ⟨1,i,v⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp [home,v,flag,anchor,update])
  have path : Call home l v ((i-l).toNat+1) true i v := ⟨1,join back last,rfl⟩
  have erase := SATPins.change (anchor i) s i .left false .stay (.inr rfl)
  simp only [Motion.offset,Int.add_zero,if_false,Bool.false_eq_true] at erase
  rw [show update (anchor i) .left none = empty by funext k; cases k <;> rfl] at erase
  exact keeping empty (pass path erase)

theorem call (pos : 0 < x.players) (i : Nat) (m : (BitTrack.read (s i)).1 = true) :
    ∃ t ≤ budget B, Call machine i (clean s) t (fresh x i) i (clean s) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x i m
  have begin := keeping empty (put x empty .left i rfl)
  obtain ⟨u,hu,l,low,high,path⟩ :=
    search x pos i m (prior x i) i (Nat.le_refl _) m (pending x i (by omega))
  rw [check,beq_self_eq_true,Bool.true_or,Bool.true_and] at path
  have finish := BooleanLink.call (fun b _ => b) path (returnTo x i l high)
  have size : (prior x i).length ≤ B := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [SATMarks.size,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  have cap : u ≤ (B+1)*SATEarlier.cost B := Nat.le_trans hu (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
  exact ⟨_,by unfold budget; omega,pass begin finish⟩

end ATL.Complexity.SATFresh
