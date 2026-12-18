import ATL.Satisfiability.Input
import ATL.Completeness.MoveTable
import ATL.Model.Effectivity

/-! Independent singleton powers (WLWW06 §2) in the original ATL grammar.
An arbitrary satisfying model must realize every labelling at a distinct
immediate successor. No assumption of injectivity of the transition map. -/
namespace ATL.Branching
open MoveTable
variable {k : Nat}

def singleton (a : Fin k) := Vector.ofFn fun i : Fin k => decide (i = a)

theorem members_singleton (a : Fin k) :
    InputFormula.members (singleton a) = (fun i => i = a) := by
  funext i
  simp [InputFormula.members, singleton]

def both (f g : InputFormula k k) : InputFormula k k := .neg (.disj (.neg f) (.neg g))

def choice (a : Fin k) : InputFormula k k :=
  both (.next (singleton a) (.atom a)) (.next (singleton a) (.neg (.atom a)))

/-- The seed is a real conjunct, avoiding an extra truth constant. -/
def chain (first : Fin k) : List (Fin k) → InputFormula k k
  | [] => choice first
  | a :: xs => both (choice a) (chain first xs)

def tree (pos : 0 < k) : InputFormula k k :=
  let first : Fin k := ⟨0, pos⟩
  chain first ((List.finRange k).erase first)

variable {S : Type} (M : Model (Fin k) S (Fin k)) (s : S)

def controls (a : Fin k) :=
  M.cpre (· = a) (fun t => M.label t a) s ∧
  M.cpre (· = a) (fun t => ¬ M.label t a) s

theorem both_iff (f g : InputFormula k k) :
    M.Satisfies (both f g).decode s ↔ M.Satisfies f.decode s ∧ M.Satisfies g.decode s :=
  M.satisfies_conj _ _ s

theorem choice_iff (a : Fin k) :
    M.Satisfies (choice a).decode s ↔ controls M s a := by
  simp only [choice, both_iff, InputFormula.decode, members_singleton, M.satisfies_next_iff_cpre]
  rfl

theorem chain_iff (first : Fin k) (xs : List (Fin k)) :
    M.Satisfies (chain first xs).decode s ↔
      controls M s first ∧ ∀ a ∈ xs, controls M s a := by
  induction xs with
  | nil => simp [chain, choice_iff]
  | cons a xs ih =>
    rw [chain, both_iff, choice_iff, ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem tree_iff (pos : 0 < k) :
    M.Satisfies (tree pos).decode s ↔ ∀ a, controls M s a := by
  unfold tree
  dsimp only
  rw [chain_iff]
  constructor
  · intro h a
    by_cases eq : a = (⟨0, pos⟩ : Fin k)
    · exact eq.symm ▸ h.1
    · exact h.2 a ((List.mem_erase_of_ne eq).mpr (List.mem_finRange a))
  · exact fun h => ⟨h _, fun a _ => h a⟩

theorem realizes (pos : 0 < k) (sat : M.Satisfies (tree pos).decode s)
    (v : Fin k → Fin 2) :
    ∃ t, M.attained s t ∧ ∀ a, M.label t a ↔ v a = 1 := by
  have powers := (tree_iff M s pos).mp sat
  have pick (a : Fin k) :
      M.cpre (· = a) (fun t => M.label t a ↔ v a = 1) s := by
    by_cases bit : v a = 1
    · exact M.cpre_mono _ (fun t ht => ⟨fun _ => bit, fun _ => ht⟩) (powers a).1
    · exact M.cpre_mono _ (fun t ht => ⟨fun h => (ht h).elim, fun h => (bit h).elim⟩) (powers a).2
  let m := fun a => Classical.choose (pick a)
  let j := fun a => m a a rfl
  refine ⟨M.next s j, ⟨j, rfl⟩, fun a => Classical.choose_spec (pick a) j ?_⟩
  intro i hi
  cases hi
  rfl

theorem distinct_successors (pos : 0 < k) (sat : M.Satisfies (tree pos).decode s) :
    ∃ hit : Fin (2^k) → S, (∀ i, M.attained s (hit i)) ∧
      ∀ i j, hit i = hit j → i = j := by
  let bits := fun i : Fin (2^k) => profileOfIndex (by decide : 0 < 2) (n := k) i
  let hit := fun i => Classical.choose (realizes M s pos sat (bits i))
  have spec (i) := Classical.choose_spec (realizes M s pos sat (bits i))
  refine ⟨hit, fun i => (spec i).1, ?_⟩
  intro i j eq
  have same : bits i = bits j := by
    funext a
    have test : bits i a = 1 ↔ bits j a = 1 :=
      (spec i).2 a |>.symm.trans ((show M.label (hit i) a ↔ M.label (hit j) a by rw [eq]).trans
        ((spec j).2 a))
    omega
  simpa only [bits, index_profile] using congrArg childIndex same

/-- Repeated destinations in the proposed cover do not weaken the bound. -/
theorem branching_bound (pos : 0 < k) (sat : M.Satisfies (tree pos).decode s)
    (xs : List S) (cover : ∀ t, M.attained s t → t ∈ xs) : 2^k ≤ xs.length := by
  obtain ⟨hit, step, inj⟩ := distinct_successors M s pos sat
  have nd : ((List.finRange (2^k)).map hit).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} ne eq => ne (inj i j eq))
      (List.nodup_finRange _))
  have sub : (List.finRange (2^k)).map hit ⊆ xs := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact cover _ (step i)
  simpa using nd.length_le_of_subset sub

end ATL.Branching
