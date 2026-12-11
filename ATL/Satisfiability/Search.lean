import ATL.Satisfiability.Candidate

namespace ATL.CandidateSearch

/-- At every sufficiently large stage a finite enumeration includes the given value. -/
private structure Enumeration (α : Type) where
  stage : Nat → List α
  covers : ∀ x, ∃ b, ∀ n, b ≤ n → x ∈ stage n

private def image (e : Enumeration α) (f : α → β) (onto : ∀ y, ∃ x, f x = y) :
    Enumeration β where
  stage n := (e.stage n).map f
  covers y := by
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨b, hb⟩ := e.covers x
    exact ⟨b, fun n hn => List.mem_map.mpr ⟨x, hb n hn, rfl⟩⟩

private def pairs (e : Enumeration α) (d : Enumeration β) : Enumeration (α × β) where
  stage n := (e.stage n).flatMap fun x => (d.stage n).map fun y => (x,y)
  covers := by
    rintro ⟨x,y⟩
    obtain ⟨b, hb⟩ := e.covers x
    obtain ⟨c, hc⟩ := d.covers y
    exact ⟨max b c, fun n hn => List.mem_flatMap.mpr
      ⟨x, hb n (by omega), List.mem_map.mpr ⟨y, hc n (by omega), rfl⟩⟩⟩

private def functions (e : Enumeration α) : (k : Nat) → Enumeration (Fin k → α)
  | 0 => ⟨fun _ => [fun i => Fin.elim0 i], fun f =>
      ⟨0, fun _ _ => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩⟩
  | k+1 => image (pairs e (functions e k)) (fun (x,t) => Fin.cases x t)
      (fun f => ⟨(f 0, fun i => f i.succ), funext (Fin.cases rfl fun _ => rfl)⟩)

private def vectors (e : Enumeration α) (k : Nat) : Enumeration (Vector α k) :=
  image (functions e k) Vector.ofFn (fun v => ⟨fun i => v[i.val], by simp⟩)

private def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: alphabet.flatMap fun x => (words alphabet k).map (x :: ·)

private theorem mem_words (xs : List α) (alphabet : List α) (n : Nat)
    (len : xs.length ≤ n) (allowed : ∀ x ∈ xs, x ∈ alphabet) : xs ∈ words alphabet n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x tail =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨x, allowed x (by simp), List.mem_map.mpr
        ⟨tail, ih tail (by simpa using len) (fun y hy => allowed y (by simp [hy])), rfl⟩⟩

private theorem common_stage (e : Enumeration α) (xs : List α) :
    ∃ b, ∀ n, b ≤ n → ∀ x ∈ xs, x ∈ e.stage n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := e.covers x
    obtain ⟨c, hc⟩ := ih
    refine ⟨max b c, fun n hn y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | mem
    · exact hb n (by omega)
    · exact hc n (by omega) y mem

private def lists (e : Enumeration α) : Enumeration (List α) where
  stage n := words (e.stage n) n
  covers xs := by
    obtain ⟨b,hb⟩ := common_stage e xs
    exact ⟨max b xs.length, fun n hn => mem_words xs _ n (by omega) (hb n (by omega))⟩

private def naturals : Enumeration Nat where
  stage n := List.range (n+1)
  covers x := ⟨x, fun n hn => List.mem_range.mpr (by omega)⟩

private def indices (q : Nat) : Enumeration (Fin q) :=
  ⟨fun _ => List.finRange q, fun x => ⟨0, fun _ _ => List.mem_finRange x⟩⟩

private def booleans : Enumeration Bool :=
  ⟨fun _ => [false,true], fun x => ⟨0, fun _ _ => by cases x <;> simp⟩⟩

/-- The membership vectors used by formula and certificate enumeration. -/
def coalitionVectors (k n : Nat) := ((vectors booleans k).stage n)

theorem coalitionVectors_cover (c : Vector Bool k) :
    ∃ b, ∀ n, b ≤ n → c ∈ coalitionVectors k n := (vectors booleans k).covers c

private def candidates (k q p : Nat) (hp : 0 < k) : Enumeration (Candidate k q p) :=
  let labels := vectors (vectors booleans p) q
  let menus := vectors (vectors naturals k) q
  let rows := vectors (lists (pairs (vectors naturals k) (indices q))) q
  image (pairs (indices q) (pairs labels (pairs menus rows)))
    (fun (s,l,m,r) => ⟨hp,s,l,m,r⟩)
    (fun ⟨_,s,l,m,r⟩ => ⟨(s,l,m,r), rfl⟩)

/-- Each successful result contains both the state count and the pointed model. -/
abbrev Witness (k p : Nat) := (q : Nat) × Candidate k q p

private def stage (k p n : Nat) : List (Witness k p) :=
  if hp : 0 < k then (List.range (n+1)).flatMap fun q =>
    ((candidates k q p hp).stage n).map fun c => ⟨q,c⟩
  else []

private theorem covers (w : Witness k p) : ∃ b, ∀ n, b ≤ n → w ∈ stage k p n := by
  obtain ⟨q,c⟩ := w
  have hp := c.players_pos
  obtain ⟨b,hb⟩ := (candidates k q p hp).covers c
  refine ⟨max q b, fun n hn => ?_⟩
  simp only [stage, dif_pos hp]
  exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨c,hb n (by omega),rfl⟩⟩

/-- Search one finite stage. A negative result leaves larger stages available. -/
def search (f : InputFormula k p) (n : Nat) : Option (Witness k p) :=
  (stage k p n).find? fun w => w.2.accepts f

theorem search_sound {f : InputFormula k p} {n} {w : Witness k p}
    (found : search f n = some w) : w.2.game.toModel.Satisfies f.decode w.2.root := by
  unfold search at found
  have accepted := List.find?_some found
  exact (w.2.accepts_iff f).mp accepted

/-- Every sufficiently large stage returns a witness for a satisfiable input. -/
theorem search_complete (f : InputFormula k p) (sat : FiniteSatisfiable f.decode) :
    ∃ b, ∀ n, b ≤ n → (search f n).isSome = true := by
  obtain ⟨q,c,hc⟩ := (Candidate.finiteSatisfiable_iff f).mp sat
  obtain ⟨b,hb⟩ := covers (k := k) (p := p) ⟨q,c⟩
  refine ⟨b, fun n hn => ?_⟩
  cases eq : search f n with
  | some => rfl
  | none =>
    have miss := List.find?_eq_none.mp eq
    exact False.elim ((miss ⟨q,c⟩ (hb n hn)) hc)

/-- Finite satisfiability is recognizable by running the stages in order. -/
theorem finiteSatisfiable_iff_found (f : InputFormula k p) :
    FiniteSatisfiable f.decode ↔ ∃ n w, search f n = some w := by
  constructor
  · intro sat
    obtain ⟨b,hb⟩ := search_complete f sat
    have hit := hb b (Nat.le_refl b)
    cases eq : search f b with
    | none => simp [eq] at hit
    | some w => exact ⟨b,w,eq⟩
  · rintro ⟨_, ⟨q,c⟩, found⟩
    exact ⟨q,c.game,c.root,search_sound found⟩

/-- A one-player atom needs a pointed model. Stage zero has none, and stage one finds one. -/
example : (search (.atom 0 : InputFormula 1 1) 0).isSome = false ∧
    (search (.atom 0 : InputFormula 1 1) 1).isSome = true := by decide

end ATL.CandidateSearch
