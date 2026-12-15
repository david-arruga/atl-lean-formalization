import ATL.Encoding.SweepSchedule

/-! A diagnostic separating the q-round evaluator from the fine upper bound.
Every state has one self-loop and satisfies the atom. The query is fixed. -/
namespace SweepSeparation
open ATL ATL.Encoding RegionPass RegionEval

abbrev instanceFor (n : Nat) : GameInput where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨n+1,Nat.succ_pos _⟩
  start := ⟨0,Nat.succ_pos _⟩
  rows s := ⟨#v[true],fun _ => ⟨1,by decide⟩,fun _ => s⟩
  formula := .always #v[true] (.atom 0)

def full (n i : Nat) : Report (n+1) := ⟨Vector.replicate (n+1) true,i*(n+1),i⟩

theorem single (n i : Nat) (s : Fin (n+1)) :
    (probesAt (instanceFor n) #v[true] (full n i))[s.val]'s.isLt = (true,1) := by
  have eq : atS (full n i) = fun _ => true := by funext t; simp [atS,full]
  unfold probesAt
  rw [eq,Vector.getElem_ofFn]
  rfl

theorem sum (n i : Nat) (l : List (Fin (n+1))) :
    (l.map fun s => ((probesAt (instanceFor n) #v[true] (full n i))[s.val]'s.isLt).2).sum =
      l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.map_cons,List.sum_cons,single,ih,List.length_cons,Nat.add_comm]

theorem layers (n i : Nat) :
    safety (instanceFor n) #v[true] (atom (instanceFor n) ⟨0,Nat.zero_lt_one⟩) i = full n i := by
  induction i with
  | zero =>
    simp [safety,atom,full,instanceFor]
  | succ i ih =>
    rw [safety,ih,sweep]
    dsimp only
    rw [sum n i,List.length_finRange]
    unfold full
    rw [Nat.succ_mul]
    congr 1
    apply Vector.ext
    intro j lt
    rw [Vector.getElem_ofFn,Vector.getElem_replicate]
    have h := single n i ⟨j,lt⟩
    simp only [full] at h
    rw [h]
    simp [atS,atom,instanceFor]

theorem transitions (n : Nat) : (instanceFor n).game.transitionCount = n+1 := by
  rw [GameBounds.count_eq]
  have count (l : List (Fin (n+1))) :
      (l.map fun s => entries ((instanceFor n).rows s).menus).sum = l.length := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
      rfl
  rw [count,List.length_finRange]

theorem exact_report (n : Nat) :
    (FlatEval.compute (encodeGame (instanceFor n))).2 =
      some ⟨true,2,n+1,(n+1)*(n+1)⟩ := by
  rw [FlatEval.same_measure,WordEval.measured,decodeGame_encode,Option.map_some]
  have result : eval (instanceFor n) (instanceFor n).formula = full n (n+1) := layers n (n+1)
  unfold WordEval.summary
  rw [← RegionEval.same,result]
  have bit : atS (full n (n+1)) (instanceFor n).start = true := by simp [atS,full]
  rw [bit]
  simp [instanceFor,rounds,InputFormula.decode,Formula.nodeCount,full]

/-- No universal constant times m times the node count pays even for
this evaluator's transition probes. This says nothing against a worklist. -/
theorem separation (c : Nat) :
    ∃ (x : GameInput) (r : WordEval.Result),
      (FlatEval.compute (encodeGame x)).2 = some r ∧
      c * x.game.transitionCount * x.formula.decode.nodeCount < r.probes := by
  refine ⟨instanceFor (2*c),_,exact_report _,?_⟩
  rw [transitions]
  change c * (2*c+1) * 2 < (2*c+1)*(2*c+1)
  rw [Nat.mul_right_comm,Nat.mul_comm c 2]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)

#print axioms exact_report
#print axioms separation

end SweepSeparation
