import ATL.Complexity.SATPairChecks

/-! Exercise the full nested controller on words with no next slots.
A live parent supplies a child, and every eventuality would force a
slot. The hypothesis restricts the correctness theorem, not the parser. -/
namespace ATL.Complexity.SATPairFragment
open Encoding SATLive SATLiveChecks SATBankTape SATChildView TypeElimination
open Voting DecisionLink DecisionSeq SATPairChecks

def scan := SATChildAny.machine (stop SATChildView.width true)
def check := follow scan (stop SATChildView.width true)
def cost (b : Nat) := SATBankRound.budget b (2^(4*b)) 0

variable (x : FormulaInput) (v : Word)

theorem forced (e : Eventuality x.players x.atoms) (h : e.claim ∈ closure x.tree) :
    slots x.tree ≠ [] := by
  suffices ∃ s, s ∈ slots x.tree by
    obtain ⟨s,hs⟩ := this
    intro eq; simp [eq] at hs
  cases e with
  | reach c a b =>
    exact ⟨(c,.until c a b),(mem_slots ..).mpr
      (closure_closed x.tree _ h _ (by simp [Eventuality.claim,obligations]))⟩
  | escape c a =>
    have g : InputFormula.always c a ∈ closure x.tree :=
      closure_closed x.tree _ h _ (by simp [Eventuality.claim,obligations])
    exact ⟨(c,.always c a),(mem_slots ..).mpr
      (closure_closed x.tree _ g _ (by simp [obligations]))⟩

theorem vacuous (none : slots x.tree = []) (reach : SATBankLoop.Reachable x v) :
    WitnessTest (stop SATChildView.width true) x v 0 := by
  intro u w i _ _
  refine ⟨0,Nat.le_refl _,true,stopped ..,iff_of_true rfl ?_⟩
  intro e h
  have mem := (SATBankLoop.invariant x reach).2.subset (List.getElem_mem (l := rows x v) i.isLt)
  exact (forced x e ((isType_of_mem mem).subset _ h) none).elim

theorem next_scan (none : slots x.tree = []) (ok : Fits x v) :
    NextTest scan x v (cost (encodeFormula x).length) := by
  intro u w i _
  rw [SATChildConcrete.trivial_next x v none i]
  let j : RootDigits x.tree := fun _ => ⟨0,by omega⟩
  obtain ⟨t,le,path⟩ := SATChildSearch.no_slots x v w u ok none j
  have nz : (rows x v).head?.isSome = true := by
    have len : 0 < (rows x v).length := Nat.zero_lt_of_lt i.isLt
    generalize rows x v = rs at len ⊢
    cases rs <;> simp_all
  rw [selectChild,dif_neg (by simp [none]),nz] at path
  have h : v.length ≤ 2^(4*(encodeFormula x).length) := by
    rw [show v.length = _ from ok]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  refine ⟨t,Nat.le_trans le ?_,path⟩
  unfold cost SATBankRound.budget
  exact Nat.add_le_add (Nat.mul_le_mul h (by unfold SATBankRound.price; omega)) (by omega)

theorem checks (none : slots x.tree = []) :
    SATPairLoop.Checks x check (cost (encodeFormula x).length) := by
  intro u reach
  exact SATPairChecks.combine (c := cost (encodeFormula x).length) (d := 0) scan (stop SATChildView.width true) x u (next_scan x u none (SATBankLoop.invariant x reach).1)
    (vacuous x u none reach)

theorem decision (w : Word) (fragment : ∀ y, SATInput.parse w = some y → slots y.tree = []) :
    ∃ k ≤ SATPruneMachine.time cost w.length, ∃ b,
      (SATPairDecision.machine check).FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  apply SATPairDecision.onWord
  intro y h
  obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp h
  exact checks y (fragment y h)

end ATL.Complexity.SATPairFragment
