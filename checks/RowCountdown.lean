import ATL.Complexity.WideRow

/-! Compatibility check for the proposed outer loop. The countdown
is supplied, never initialized or decremented here. The test asks if a
row can still read the state count and find its virtual left blank. -/
namespace RowCountdown
open ATL.Encoding ATL.Encoding.Block ATL.Complexity
open DecisionLink GapTape

def interval (j : Nat) : Gap 1 := ⟨0,j,fun _ => 0⟩

def supplied (j : Nat) (w : Word) : Tape 9 := fun i =>
  if -(j : Int) ≤ i ∧ i < 0 then .work 8 else Machine.initialTape w i

theorem layout (j : Nat) (w : Word) :
    (fun i => expand (interval j) (Machine.initialTape (a := 8) w) (i+j)) =
      supplied j w := by
  funext i
  unfold expand interval supplied
  dsimp only
  by_cases a : i + j < 0
  · rw [if_pos a,if_neg (by omega),Machine.initialTape_blank _ _ (Or.inl a),
      Machine.initialTape_blank _ _ (Or.inl (by omega))]
    rfl
  rw [if_neg a,Int.zero_add]
  by_cases b : i < 0
  · rw [if_pos (by omega),if_pos (by omega)]
    rfl
  rw [if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]
  exact congrFun (AlphabetLift.initial (a := 8) 1 w) i

theorem shifted {n : Nat} {M : Machine n 8} {i t : Nat} {w : Word} {b : Bool}
    {k : Int} {v : Tape 8} (j : Nat) (h : Call M i (Machine.initialTape w) t b k v) :
    ∃ u ≤ t*(j+2), Call (GapControl.sim M 1) i (supplied j w) u b
      (addr (interval j) k-j) (fun z => expand (interval j) v (z+j)) := by
  obtain ⟨u,le,q,p,e⟩ := GapSimulation.call (interval j) h
  have x := TapeShift.translate j p
  have a : addr (interval j) i-j = i := by
    unfold addr interval
    dsimp only
    rw [if_neg (by omega),Int.add_sub_cancel]
  simp only [TapeShift.shift,a,layout] at x
  exact ⟨u,le,q,x,e⟩

theorem compatible (k p q : Positive) (g w : Word) (j : Nat) :
    let a := FieldGap.headers k p q ++ g
    let s := a ++ w
    let out := RowScan.row k.val p.val q.val w
    ∃ u ≤ 40*(s.length+5)^4*(j+2), ∃ i v,
      Call (GapControl.sim WideRow.machine 1) a.length (supplied j s) u out.isSome i v ∧
        ∀ r, out = some r → i+r.length = s.length ∧ v = supplied j s := by
  have h := WideRow.reads k p q g w
  dsimp only at h ⊢
  cases e : RowScan.row k.val p.val q.val w with
  | none =>
    rw [e] at h
    obtain ⟨t,le,_,_,x⟩ := h
    obtain ⟨u,l,y⟩ := shifted j x
    exact ⟨u,Nat.le_trans l (Nat.mul_le_mul_right _ le),_,_,y,by simp⟩
  | some r =>
    rw [e] at h
    obtain ⟨_,len,t,le,x⟩ := h
    obtain ⟨u,l,y⟩ := shifted j x
    refine ⟨u,Nat.le_trans l (Nat.mul_le_mul_right _ le),_,_,y,?_⟩
    intro z ez
    cases ez
    refine ⟨?_,layout j _⟩
    unfold addr interval
    dsimp only
    rw [if_neg (by omega)]
    omega

#print axioms RowCountdown.layout
#print axioms RowCountdown.shifted
#print axioms RowCountdown.compatible
end RowCountdown
