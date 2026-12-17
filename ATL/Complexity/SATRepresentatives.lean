import ATL.Complexity.SATDistinct
import ATL.Complexity.SATReadback

/-! Keeping the earliest occurrence of each payload before expanding
it preserves the exact order of the final duplicate-free closure. -/
namespace ATL.Complexity.SATRepresentatives
open Encoding SATIndex SATIntervals SATClosure SATDistinct

theorem earliest (xs : List Nat) (key : Nat → Word) (keep : Nat → Bool)
    (ord : xs.Pairwise (· < ·))
    (ok : ∀ i ∈ xs, keep i = true ↔ ∀ j ∈ xs, j < i → key i ≠ key j) :
    (xs.filter keep).map key = (xs.map key).eraseDups := by
  match xs with
  | [] => rfl
  | i :: xs =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
    have root : keep i = true := (ok i (by simp)).mpr (by
      intro j hj less
      rcases List.mem_cons.mp hj with rfl | m
      · omega
      have := lt j m
      omega)
    rw [List.filter_cons,if_pos root,List.map_cons,List.map_cons,List.eraseDups_cons,
      List.filter_map]
    congr 1
    let ys := xs.filter (fun j => !(key j == key i))
    have step : ∀ j ∈ ys, keep j = true ↔ ∀ l ∈ ys, l < j → key j ≠ key l := by
      intro j hj
      obtain ⟨m,ne⟩ := List.mem_filter.mp hj
      have diff : key j ≠ key i := by simpa using ne
      rw [ok j (List.mem_cons_of_mem _ m)]
      constructor
      · exact fun h l hl => h l (List.mem_cons_of_mem _ (List.mem_filter.mp hl).1)
      · intro h l hl less
        rcases List.mem_cons.mp hl with rfl | inside
        · exact diff
        intro e
        have d : key l ≠ key i := e ▸ diff
        exact h l (List.mem_filter.mpr ⟨inside,by simp [d]⟩) less e
    have eq : xs.filter keep = ys.filter keep := by
      unfold ys
      rw [List.filter_filter]
      apply List.filter_congr
      intro j hj
      by_cases yes : keep j = true
      · have d := (ok j (List.mem_cons_of_mem _ hj)).mp yes i (by simp) (lt j hj)
        simp [yes,d]
      · simp [yes]
    rw [eq]
    exact earliest ys key keep (sorted.filter _) step
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem discard (w : Word) (xs : List Word) (g : Word → List Word)
    (zero : g w = []) : (xs.filter fun v => !(v == w)).flatMap g = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    by_cases h : v = w
    · subst v; simp [zero,ih]
    · simp [h,ih]

theorem expand_once (xs : List Word) (g : Word → List Word) :
    (xs.eraseDups.flatMap g).eraseDups = (xs.flatMap g).eraseDups := by
  match xs with
  | [] => rfl
  | w :: ws =>
    let f := fun y => !(g w).elem y
    let h := fun v => (g v).filter f
    have zero : h w = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      simp [f,hy]
    rw [List.eraseDups_cons,List.flatMap_cons,List.flatMap_cons,List.eraseDups_append,
      List.eraseDups_append]
    simp only [List.removeAll,List.filter_flatMap]
    congr 1
    exact (expand_once (ws.filter fun v => !(v == w)) h).trans
      (congrArg List.eraseDups (discard w ws h zero))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

def original (v : DecisionLink.Tape SATFlags.space) : DecisionLink.Tape 21 := fun i =>
  let z := (TrackProduct.read 0 SATTracks.width (SATPhysical.exchange (v i))).2
  (SATPins.get (TrackProduct.read 16 SATPins.alphabet z).2).2

theorem restore (x : FormulaInput) : original (output x) = result x := by
  funext i
  simp only [original,output,SATPhysical.physical,SATPhysical.twice,SATFlags.board,
    SATFresh.clean,SATTracks.box,SATPins.store,SATPins.get,TrackProduct.tape,
    TrackProduct.unpack]

def selected (v : DecisionLink.Tape SATFlags.space) (n : Nat) :=
  (SATReadback.addresses (original v) n).filter fun i => flag v i == .input true

theorem keys (x : FormulaInput) :
    let w := encodeFormula x
    let key := slice x.players x.atoms w
    (selected (output x) w.length).map key = ((positions x).map key).eraseDups := by
  dsimp only [selected]
  rw [restore,SATReadback.marks]
  apply earliest _ _ _ (OpPositions.ordered ..).1
  intro i hi
  change i ∈ positions x at hi
  rw [flags,if_pos hi,beq_iff_eq,Symbol.input.injEq,SATFresh.first_iff]
  obtain ⟨_,_,a,_⟩ := SATIntervals.marked x i ((SATMarks.marked_iff x i).mpr ⟨i,hi,rfl⟩)
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  obtain ⟨_,_,b,_⟩ := SATIntervals.marked x j ((SATMarks.marked_iff x j).mpr ⟨j,hj,rfl⟩)
  simp only [SATTrial.item,a,b,ne_eq,Option.some.injEq,SATIntervals.compare a b]

def recover (v : DecisionLink.Tape SATFlags.space) (n : Nat) :=
  let w := SATReadback.bits (original v) n
  match readHeader w with
  | none => []
  | some (k,r) =>
    match readHeader r with
    | none => []
    | some (p,_) => (generate k p w (selected v n)).eraseDups

theorem recover_eq (x : FormulaInput) :
    recover (output x) (encodeFormula x).length = (TypeElimination.closure x.tree).map payload := by
  have e := keys x
  dsimp only at e
  have gen : (generate x.players x.atoms (encodeFormula x)
      (selected (output x) (encodeFormula x).length)).eraseDups =
      (TypeElimination.closure x.tree).map payload := by
    rw [generate,e,expand_once]
    exact closure_eq x
  unfold recover
  rw [restore,SATReadback.original]
  simp only [encodeFormula,putFormula,readHeader_putHeader] at gen ⊢
  exact gen

end ATL.Complexity.SATRepresentatives
