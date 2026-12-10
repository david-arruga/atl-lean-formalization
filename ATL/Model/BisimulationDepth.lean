import ATL.Model.HennessyMilner

/-! Finite-round alternating bisimulation, bounded modal depth and a
finite-state stopping bound. Round zero compares the atomic labels. -/
namespace ATL
variable {Agent Atom S T : Type}

/-- Greatest number of nested temporal operators on a syntax-tree branch.
On the next fragment these operators are all strategic X. -/
def Formula.modalDepth : Formula Agent Atom → Nat
  | .atom _ => 0
  | .neg f => f.modalDepth
  | .disj f g => max f.modalDepth g.modalDepth
  | .next _ f | .always _ f => f.modalDepth + 1
  | .until _ f g => max f.modalDepth g.modalDepth + 1

namespace Model
variable (M : Model Agent S Atom) (N : Model Agent T Atom)

def nextAtDepth (d : Nat) : BooleanFragment Agent Atom where
  mem f := f.NextOnly ∧ f.modalDepth ≤ d
  atom _ := ⟨trivial, Nat.zero_le _⟩
  neg h := h
  disj h k := ⟨⟨h.1,k.1⟩, Nat.max_le.mpr ⟨h.2,k.2⟩⟩

private def refineRelation (R : S → T → Prop) (s : S) (t : T) :=
  (∀ p, M.label s p ↔ N.label t p) ∧ M.MatchesMovesAt N.toGame R s t ∧ N.MatchesMovesAt M.toGame (fun v u => R u v) t s

def bisimRound : Nat → S → T → Prop
  | 0 => fun s t => ∀ p, M.label s p ↔ N.label t p
  | d+1 => refineRelation M N (bisimRound d)

private theorem match_mono {R R' : S → T → Prop} (inc : ∀ u v, R u v → R' u v)
    {s t} (h : M.MatchesMovesAt N.toGame R s t) : M.MatchesMovesAt N.toGame R' s t := by
  intro C m
  obtain ⟨k, hk⟩ := h C m
  refine ⟨k, fun v hv => ?_⟩
  obtain ⟨u, hu, hr⟩ := hk v hv
  exact ⟨u, hu, inc u v hr⟩

theorem bisimRound_decreasing (d : Nat) (s : S) (t : T) :
    M.bisimRound N (d+1) s t → M.bisimRound N d s t := by
  induction d generalizing s t with
  | zero => exact fun h => h.1
  | succ d ih =>
    exact fun h => ⟨h.1, match_mono M N ih h.2.1, match_mono N M (fun v u => ih u v) h.2.2⟩

private theorem next_transfer {R : S → T → Prop} {s t} (h : M.MatchesMovesAt N.toGame R s t)
    (C : Agent → Prop) (f : Formula Agent Atom)
    (ih : ∀ u v, R u v → M.Satisfies f u → N.Satisfies f v) :
    M.Satisfies (.next C f) s → N.Satisfies (.next C f) t := by
  rw [M.satisfies_next_iff_cpre, N.satisfies_next_iff_cpre]
  rintro ⟨m, force⟩
  obtain ⟨k, replies⟩ := h C m
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, hr⟩ := replies _ ⟨j,hj,rfl⟩
  exact ih _ _ hr (force i hi)

private theorem round_agrees {d : Nat} {s t} (h : M.bisimRound N d s t) :
    M.AgreeOn N (nextAtDepth d).mem s t := by
  intro f hf
  obtain ⟨frag, bound⟩ := hf
  induction f generalizing d s t with
  | atom p => cases d with | zero => exact h p | succ _ => exact h.1 p
  | neg f ih => exact not_congr (ih h frag bound)
  | disj f g ih jh =>
    exact or_congr (ih h frag.1 (Nat.max_le.mp bound).1) (jh h frag.2 (Nat.max_le.mp bound).2)
  | next C f ih =>
    change f.modalDepth + 1 ≤ d at bound
    cases d with
    | zero => omega
    | succ d =>
      have agreement := fun u v (hr : M.bisimRound N d u v) => ih hr frag (Nat.le_of_succ_le_succ bound)
      exact ⟨next_transfer M N h.2.1 C f (fun u v hr => (agreement u v hr).mp),
        next_transfer N M h.2.2 C f (fun v u hr => (agreement u v hr).mpr)⟩
  | always | «until» => contradiction

theorem bisimRound_iff_agreeOn (left : M.ImageFinite) (right : N.ImageFinite)
    (d : Nat) (s : S) (t : T) :
    M.bisimRound N d s t ↔ M.AgreeOn N (nextAtDepth d).mem s t := by
  refine ⟨round_agrees M N, ?_⟩
  induction d generalizing s t with
  | zero => exact fun h p => h (.atom p) ((nextAtDepth 0).atom p)
  | succ d ih =>
    intro h
    have lift C f (hf : (nextAtDepth d).mem f) :=
      h (.next C f) ⟨hf.1, Nat.succ_le_succ hf.2⟩
    refine ⟨fun p => h (.atom p) ((nextAtDepth _).atom p), ?_, ?_⟩
    · exact match_mono M N ih (match_of_fragment M N _ left right (fun C f hf => (lift C f hf).mp))
    · apply match_mono N M (R := fun v u => N.AgreeOn M (nextAtDepth d).mem v u)
        (fun v u eqv => ih u v (fun f hf => (eqv f hf).symm))
      exact match_of_fragment N M _ right left (fun C f hf => (lift C f hf).mpr)

variable {q r : Nat} (A : Model Agent (Fin q) Atom) (B : Model Agent (Fin r) Atom)

/-- At most q*r state pairs can be removed. Once a round fails to remove
a pair, applying the same refinement operator cannot change the relation. -/
theorem bisimRound_stable : A.bisimRound B (q*r) = A.bisimRound B (q*r+1) := by
  classical
  let pairs := (List.finRange q).flatMap fun u => (List.finRange r).map (u, ·)
  have covers (s : Fin q) (t : Fin r) : (s,t) ∈ pairs := by simp [pairs, List.mem_finRange]
  have count (xs : List (Fin q)) :
      (xs.flatMap fun u => (List.finRange r).map (u, ·)).length = xs.length * r := by
    induction xs with
    | nil => simp
    | cons u xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_finRange, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  have size : pairs.length = q*r := by simpa [pairs] using count (List.finRange q)
  let R := A.bisimRound B
  let removed (n : Nat) := pairs.filter fun z => decide (¬ R n z.1 z.2)
  have mem (n : Nat) (s : Fin q) (t : Fin r) : (s,t) ∈ removed n ↔ ¬ R n s t := by
    simp [removed, covers]
  have sub (n : Nat) : (removed n).Sublist (removed (n+1)) := by
    have eq : (removed (n+1)).filter (fun z => decide (¬ R n z.1 z.2)) = removed n := by
      unfold removed
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _
      by_cases h : R n z.1 z.2
      · simp [h]
      · have later : ¬ R (n+1) z.1 z.2 := fun h' => h (A.bisimRound_decreasing B n z.1 z.2 h')
        simp [h, later]
    rw [← eq]
    exact List.filter_sublist
  change R (q*r) = R (q*r+1)
  apply Classical.byContradiction
  intro unstable
  have persist (n k : Nat) (eq : R n = R (n+1)) : R (n+k) = R (n+k+1) := by
    induction k with
    | zero => exact eq
    | succ k ih => exact congrArg (refineRelation A B) ih
  have growth (n : Nat) (hn : n ≤ q*r) : (removed n).length < (removed (n+1)).length := by
    apply Nat.lt_of_le_of_ne (sub n).length_le
    intro sameLength
    have same := (sub n).length_eq.mp sameLength
    have fixed : R n = R (n+1) := by
      funext s t
      apply propext
      have neg : (¬ R n s t) ↔ ¬ R (n+1) s t := by rw [← mem, same, mem]
      exact ⟨fun h => Classical.byContradiction fun no => neg.mpr no h, fun h => Classical.byContradiction fun no => neg.mp no h⟩
    exact unstable (by simpa only [Nat.add_sub_of_le hn] using persist n (q*r-n) fixed)
  have lower (n : Nat) (hn : n ≤ q*r+1) : n ≤ (removed n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (growth n (by omega))
  have upper : (removed (q*r+1)).length ≤ q*r :=
    size ▸ List.length_filter_le _ pairs
  have := lower (q*r+1) (Nat.le_refl _)
  omega

theorem bisimRound_bisimulation : AlternatingBisimulation A B (A.bisimRound B (q*r)) := by
  have step {s t} (h : A.bisimRound B (q*r) s t) : A.bisimRound B (q*r+1) s t :=
    A.bisimRound_stable B ▸ h
  exact ⟨fun {_ _} h => (step h).1, fun {_ _} h => (step h).2.1, fun {_ _} h => (step h).2.2⟩

theorem bisimRound_iff_logicallyEquivalent (s : Fin q) (t : Fin r) :
    A.bisimRound B (q*r) s t ↔ A.LogicallyEquivalent B s t :=
  ⟨fun h f => (A.bisimRound_bisimulation B).satisfies_iff f h,
   fun h => (A.bisimRound_iff_agreeOn B (Game.imageFinite_fin _) (Game.imageFinite_fin _) _ s t).mpr
     (fun f _ => h f)⟩

/-- A separator true on the left has at most q*r nested strategic Xs. -/
theorem exists_bounded_separator {s : Fin q} {t : Fin r} (h : ¬ A.LogicallyEquivalent B s t) :
    ∃ f, f.NextOnly ∧ f.modalDepth ≤ q*r ∧ A.Satisfies f s ∧ ¬ B.Satisfies f t := by
  have fails := fun agree => h ((A.bisimRound_iff_logicallyEquivalent B s t).mp
    ((A.bisimRound_iff_agreeOn B (Game.imageFinite_fin _) (Game.imageFinite_fin _) _ s t).mpr agree))
  obtain ⟨f, hf, yes, no⟩ := fragment_separator A B (nextAtDepth (q*r)) fails
  exact ⟨f, hf.1, hf.2, yes, no⟩

end Model
end ATL
