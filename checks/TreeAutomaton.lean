import ATL.Satisfiability.TreeAlphabet

/-! SAT-012 regression cases on the actual finite machine. -/
namespace ATL.TreeAutomaton.Tests
open FinalTree

def nobody : Fin 1 → Prop := fun _ => False
def goal : Form 1 1 := .atom 0
def eventual : Form 1 1 := .eventually 0 nobody goal
def dark : Tree 1 1 1 := fun _ _ => False
def flash : Tree 1 1 1 := fun x _ => x = []

/-- A local unfolding can keep asking for the same eventuality forever.
The Büchi machine must reject that tree. -/
theorem postpone :
    delta (dark []) (fun (_ : Dir 1 1) c g => c = false ∧ g = eventual) false eventual ∧
    ¬ (machine 1 false eventual).Accepts dark := by
  constructor
  · exact Or.inr ⟨Or.inr id, (fun _ _ => 0), fun _ _ => ⟨rfl, rfl⟩⟩
  · rw [language (by decide : 0 < 1)]
    intro win
    let M := regularTree (by decide : 0 < 1) dark
    have impossible := (M.reachUntil_iff_exists_layer
      (finite_image (by decide : 0 < 1) dark) nobody (M.Satisfies (.truth 0))
        (M.Satisfies goal) []).mp win
    obtain ⟨m, hm⟩ := impossible
    have none (i : Nat) (x : Addr 1 1) :
        ¬ M.untilLayer nobody (M.Satisfies (.truth 0)) (M.Satisfies goal) i x := by
      induction i generalizing x with
      | zero => exact id
      | succ i ih =>
        rintro (hit | ⟨_, a, force⟩)
        · exact hit
        · exact ih _ (force (fun _ => (0 : Fin 1)) (fun _ h => h.elim))
    exact none m [] hm

theorem immediate : (machine 1 false eventual).Accepts flash := by
  rw [language (by decide : 0 < 1)]
  exact (regularTree (by decide : 0 < 1) flash).satisfies_until_of_right
    nobody (.truth 0) (ψ := goal) (s := []) rfl

theorem persistent : (machine 1 false (.always nobody goal.neg)).Accepts dark := by
  rw [language (by decide : 0 < 1)]
  exact ⟨fun _ _ _ h => h.elim, fun _ _ _ => id⟩

/-- Two negative X tests must be answered on the very same direction
when there is only one possible profile. -/
theorem shared_direction (Y : Requests 1 1 2)
    (test : delta (fun _ => False) Y true
      (.disj (.next nobody (.atom 0)) (.next nobody (.atom 1)))) :
    Y 0 true (.atom 0) ∧ Y 0 true (.atom 1) := by
  have hit (g : Form 1 2) (h : delta (fun _ => False) Y true (.next nobody g)) :
      Y 0 true g := by
    obtain ⟨j, _, yes⟩ := h (fun _ _ => 0)
    have e : MoveTable.childIndex j = (0 : Dir 1 1) := by apply Fin.ext; have lt := (MoveTable.childIndex j).isLt; simp at lt; omega
    rwa [e] at yes
  exact ⟨hit _ test.1, hit _ test.2⟩

#print axioms postpone
#print axioms immediate
#print axioms persistent
#print axioms shared_direction
end ATL.TreeAutomaton.Tests
