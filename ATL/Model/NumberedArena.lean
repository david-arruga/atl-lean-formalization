import ATL.Game.IndexedWorklist

namespace ATL.FiniteCGS
open Game.MoveArena Attractor.Indexed
variable {k q p : Nat} (S : FiniteCGS k q p) (A : Fin k → Prop)
private abbrev V := Node S.toModel.toGame A

variable [DecidableEq (Node S.toModel.toGame A)]

def arenaVertices := ((S.arenaEdgeList A).map Prod.fst).eraseDups

private theorem covers (x : S.V A) : x ∈ S.arenaVertices A := by
  let B := arena S.toModel.toGame A
  let j (a : Bool) := Classical.choice (B.actionNonempty x a)
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨(x,B.next x j), (S.mem_arenaEdgeList A x _).mpr ⟨j,rfl⟩, rfl⟩)

private theorem dedup_spec [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => exact ⟨.nil, Nat.le_refl _⟩
  | a :: tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    obtain ⟨nd, size⟩ := dedup_spec (tail.filter fun b => !b == a)
    refine ⟨⟨?_, nd⟩, Nat.succ_le_succ (Nat.le_trans size (List.length_filter_le ..))⟩
    intro mem
    have := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simpa using this
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

abbrev ArenaId := Fin (S.arenaVertices A).length

def arenaId (x : S.V A) : S.ArenaId A :=
  ⟨(S.arenaVertices A).idxOf x, List.idxOf_lt_length_of_mem (S.covers A x)⟩

def arenaNode (i : S.ArenaId A) : S.V A := (S.arenaVertices A)[i.val]

@[simp] theorem node_id (x : S.V A) : S.arenaNode A (S.arenaId A x) = x := List.getElem_idxOf ..
@[simp] theorem id_node (i : S.ArenaId A) : S.arenaId A (S.arenaNode A i) = i :=
  Fin.ext ((dedup_spec _).1.idxOf_getElem i.val i.isLt)

def numberedEdges : List (S.ArenaId A × S.ArenaId A) :=
  (S.arenaEdgeList A).map fun (x,y) => (S.arenaId A x, S.arenaId A y)

private theorem adjacent (i j : S.ArenaId A) :
    j ∈ (build (S.numberedEdges A)).succ i ↔
      (arena S.toModel.toGame A).Edge (S.arenaNode A i) (S.arenaNode A j) := by
  rw [← List.count_pos_iff, (build_counts _ i j).1, List.count_pos_iff, ← S.mem_arenaEdgeList]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,mem,eq⟩ := List.mem_map.mp h
    have hx : S.arenaId A x = i := congrArg Prod.fst eq
    have hy : S.arenaId A y = j := congrArg Prod.snd eq
    simpa only [← hx, ← hy, node_id] using mem
  · intro h
    exact List.mem_map.mpr ⟨_,h,by simp⟩

private def owns {G : Game (Fin k) (Fin q)} {C} (player : Bool) : Node G C → Bool
  | .original _ => !player
  | .pending _ _ => player
private def goal {G : Game (Fin k) (Fin q)} {C} (T : Fin q → Bool) : Node G C → Bool
  | .original s => T s
  | .pending _ _ => false

private def numberedAttractor (player : Bool) (T : Fin q → Bool) (s : Fin q) : Bool :=
  let r := solve (S.numberedEdges A) (fun i => owns player (S.arenaNode A i))
    (fun i => goal T (S.arenaNode A i))
  r.counters.seen (S.arenaId A (.original s))

def numberedReach := S.numberedAttractor A false

/-- Safety holds outside the responder's attractor to an unsafe original state. -/
def numberedSafe (P : Fin q → Bool) (s : Fin q) : Bool :=
  !(S.numberedAttractor A true (fun t => !P t) s)

private theorem predecessor (player : Bool) (P : S.V A → Prop) (x : S.V A) :
    (arena S.toModel.toGame A).cpre (· = player) P x ↔
      if owns player x then ∃ y, (arena S.toModel.toGame A).Edge x y ∧ P y
      else ∀ y, (arena S.toModel.toGame A).Edge x y → P y := by
  let B := arena S.toModel.toGame A
  cases x with
  | original t =>
    have ctrl : B.Controls (.original t) false := fun _ _ h => congrArg (Node.pending t) h
    cases player
    · rw [ctrl.cpre_of_member (C := (· = false)) rfl]
      exact ⟨fun ⟨j,h⟩ => ⟨_,⟨j,rfl⟩,h⟩, fun ⟨_,⟨j,eq⟩,h⟩ => ⟨j,eq ▸ h⟩⟩
    · rw [ctrl.cpre_of_nonmember (C := (· = true)) (by decide)]
      exact ⟨fun all _ ⟨j,eq⟩ => eq ▸ all j, fun all j => all _ ⟨j,rfl⟩⟩
  | pending t m =>
    have ctrl : B.Controls (.pending t m) true := fun _ _ h =>
      congrArg (fun r : {u // S.toModel.moveOutcome A t m u} => Node.original r.val) h
    cases player
    · rw [ctrl.cpre_of_nonmember (C := (· = false)) (by decide)]
      exact ⟨fun all _ ⟨j,eq⟩ => eq ▸ all j, fun all j => all _ ⟨j,rfl⟩⟩
    · rw [ctrl.cpre_of_member (C := (· = true)) rfl]
      exact ⟨fun ⟨j,h⟩ => ⟨_,⟨j,rfl⟩,h⟩, fun ⟨_,⟨j,eq⟩,h⟩ => ⟨j,eq ▸ h⟩⟩

private theorem numberedAttractor_correct (player : Bool) (T : Fin q → Bool) (s : Fin q) :
    S.numberedAttractor A player T s = true ↔ (arena S.toModel.toGame A).reachUntil
      (· = player) (fun _ => True) (liftRegion S.toModel.toGame A (fun t => T t = true) False)
      (.original s) := by
  let es := S.numberedEdges A
  let g := build es
  let B := arena S.toModel.toGame A
  let TG := liftRegion S.toModel.toGame A (fun t => T t = true) False
  let W := B.reachUntil (· = player) (fun _ => True) TG
  let owner (i : S.ArenaId A) := owns player (S.arenaNode A i)
  let target (i : S.ArenaId A) := goal T (S.arenaNode A i)
  have label (i : S.ArenaId A) : target i = true ↔ TG (S.arenaNode A i) := by
    unfold target TG
    cases S.arenaNode A i <;> simp [goal, liftRegion]
  have rule (todo : List (S.ArenaId A)) (i : S.ArenaId A) :
      Attractor.eligible g.succ owner target todo i = true ↔
      TG (S.arenaNode A i) ∨ B.cpre (· = player) (fun x => S.arenaId A x ∉ todo) (S.arenaNode A i) := by
    rw [S.predecessor]
    unfold Attractor.eligible owner
    cases h : owns player (S.arenaNode A i) <;>
      simp only [h, Bool.false_eq_true, if_false, if_true, Bool.or_eq_true, label,
        List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
    · apply or_congr Iff.rfl
      constructor
      · intro all x edge
        apply all
        apply (S.adjacent A _ _).mpr
        simpa using edge
      · intro all j mem
        simpa using all _ ((S.adjacent A i j).mp mem)
    · apply or_congr Iff.rfl
      constructor
      · rintro ⟨j,mem,good⟩
        exact ⟨_,(S.adjacent A i j).mp mem,by simpa using good⟩
      · rintro ⟨x,edge,good⟩
        exact ⟨_, (S.adjacent A i (S.arenaId A x)).mpr (by simpa using edge),good⟩
  have reverse (i j : S.ArenaId A) (mem : j ∈ g.succ i) : i ∈ g.pred j := by
    have counts := build_counts es i j
    exact List.count_pos_iff.mp (by rw [counts.2, ← counts.1]; exact List.count_pos_iff.mpr mem)
  let vertices := List.finRange (S.arenaVertices A).length
  let rest := Attractor.remaining vertices g.succ g.pred owner target
  have addMark (todo : List (S.ArenaId A)) (marked : ∀ i, i ∉ todo → W (S.arenaNode A i))
      (i : S.ArenaId A) (hit : Attractor.eligible g.succ owner target todo i = true) : W (S.arenaNode A i) := by
    apply (B.reachUntil_unfold (· = player) (fun _ => True) TG _).mpr
    rcases (rule todo i).mp hit with h | pre
    · exact Or.inl h
    · exact Or.inr ⟨trivial, B.cpre_mono (· = player) (fun x hx => by simpa using marked _ hx) pre⟩
  obtain ⟨sound,closed⟩ := Attractor.run_spec g.succ g.pred owner target reverse _ addMark vertices vertices
    (fun i no => (no (List.mem_finRange i)).elim) (fun _ h _ => h)
  have complete (x : S.V A) : W x → S.arenaId A x ∉ rest := by
    apply B.reachUntil_induction (· = player) (fun _ => True) TG (fun t => S.arenaId A t ∉ rest)
    intro t step mem
    apply closed _ mem
    apply (rule rest _).mpr
    rw [node_id]
    exact step.elim Or.inl (fun h => Or.inr h.2)
  refine ((solve_spec es owner target).2 _).trans ⟨?_, complete _⟩
  intro hit
  simpa using sound _ hit

/-- The proposer wins reachability precisely when the original coalition can force the target. -/
theorem numberedReach_correct (T : Fin q → Bool) (s : Fin q) :
    S.numberedReach A T s = true ↔ S.toModel.reachUntil A (fun _ => True) (fun t => T t = true) s :=
  (S.numberedAttractor_correct A false T s).trans (eventually_iff S.toModel.toGame A _ s).symm

/-- Turn-based determinacy is used on the proposal/response arena for the same coalition. -/
theorem numberedSafe_correct (P : Fin q → Bool) (s : Fin q) :
    S.numberedSafe A P s = true ↔ S.toModel.safe A (fun t => P t = true) s := by
  let G := S.toModel.toGame
  let bad := liftRegion G A (fun t => (!P t) = true) False
  have roles : (fun a : Bool => ¬ a = true) = protagonist := by
    funext a
    cases a <;> simp [protagonist]
  have good : (fun x => ¬ bad x) = liftRegion G A (fun t => P t = true) True := by
    funext x
    cases x <;> simp [bad, liftRegion]
  have dual := (turnBased G A).not_reach_iff_safe_complement (· = true) bad (.original s)
  rw [roles, good] at dual
  rw [safe_iff G A]
  change (!S.numberedAttractor A true (fun t => !P t) s) = true ↔ _
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  exact (neg _).trans ((not_congr (S.numberedAttractor_correct A true (fun t => !P t) s)).trans dual)

/-- Worklist costs after numbering the AHK arena of an explicit CGS.
Here m counts original table entries, including profiles with the same successor. -/
theorem numberedReach_work (owner target : S.ArenaId A → Bool) :
    let edges := S.numberedEdges A
    let r := solve edges owner target
    visits (build edges) r.expanded ≤ 2 * S.transitionCount ∧ r.pops ≤ 4 * S.transitionCount := by
  let edges := S.numberedEdges A
  have E : edges.length = 2 * S.transitionCount := by
    simp [edges, numberedEdges, arenaEdgeList_length]
  have V : (S.arenaVertices A).length ≤ 2 * S.transitionCount := by
    simpa only [arenaVertices, List.length_map, arenaEdgeList_length] using
      (dedup_spec ((S.arenaEdgeList A).map Prod.fst)).2
  obtain ⟨_, visitsBound, popBound⟩ := solve_work edges owner target
  constructor
  · exact Nat.le_trans visitsBound (Nat.le_of_eq E)
  · apply Nat.le_trans popBound
    rw [E]
    omega

end ATL.FiniteCGS
