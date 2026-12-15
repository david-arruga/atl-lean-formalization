import ATL.Complexity.IndexedLoop

/-! A uniform physical decider parameterized by the supported instructions.
The test is a specification only. The transition table receives no oracle. -/
namespace ATL.Complexity.IndexedDecision
open Encoding Instructions DecisionLink DecisionSeq IndexedLoop RowOffsets

abbrev Policy := (x : GameInput) → Op x.players.val x.atoms.val → Bool
def supported (P : Policy) (x : GameInput) := (code x.formula).reverse.all (P x)
def answer (P : Policy) (w : Word) : Bool :=
  match decodeGame w with
  | none => false
  | some x => supported P x && x.check

theorem semantic (P : Policy) (w : Word) :
    answer P w = true ↔ ∃ x, w = encodeGame x ∧ supported P x = true ∧
      x.game.toModel.Satisfies x.formula.decode x.start := by
  simp only [← GameInput.check_correct,← decodeGame_iff]
  unfold answer
  cases decodeGame w <;> simp

variable {n : Nat} (M : Machine n 45)

abbrev readout := RowTrack.lift RegionAnswer.machine
abbrev core := follow DualIndex.machine (follow (driver M) readout)
abbrev machine := follow (AlphabetLift.extend 36 WordValidator.machine) (core M)

def budget (N b : Nat) := 113*(N+5)^6 + (N*b+2*N+3) + 20*(N+2)^2
def cost (N b : Nat) := WordValidator.time N + budget N b

variable {M} {P : Policy} {B : Nat → Nat}

theorem canonical (x : GameInput) {b : Nat} (body : Local M x (P x) b) :
    let w := encodeGame x
    ∃ t ≤ budget w.length b, ∃ i v,
      Call (core M) 0 (Machine.initialTape w) t (answer P w) i v := by
  obtain ⟨t,a,h⟩ := DualIndex.call x
  obtain ⟨u,c,i,s,g,post⟩ := IndexedLoop.compiled body
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).nodes
  have := Nat.mul_le_mul_right b (show x.formula.decode.nodeCount ≤ (encodeGame x).length by omega)
  change Call _ _ _ _ (supported P x) _ _ at g
  cases e : supported P x with
  | false =>
    rw [e] at g
    refine ⟨t+u,by unfold budget; omega,i,s,?_⟩
    simpa [answer,e] using pass h (fail readout g)
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e] at g
    obtain ⟨v,d,j,z,f⟩ := RegionAnswer.readout x (RegionEval.eval x x.formula)
    rw [RegionEval.same] at f
    refine ⟨t+(u+v),by unfold budget; omega,j,RowTrack.tape (marks x) z,?_⟩
    simpa [answer,e] using pass h (pass g (RowTrack.call (marks x) f))

theorem total (ops : ∀ x, Local M x (P x) (B (encodeGame x).length)) (w : Word) :
    ∃ t ≤ cost w.length (B w.length), (machine M).FirstHalt w t (answer P w) := by
  obtain ⟨t,le,i,v,f,post⟩ := WordValidator.call w
  have y := AlphabetLift.call 36 f
  rw [AlphabetLift.initial] at y
  cases e : GameScan.valid w with
  | false =>
    rw [e] at y
    have no : decodeGame w = none := by
      cases h : decodeGame w with
      | none => rfl
      | some x =>
        have := (GameScan.valid_iff w).mpr ⟨x,(decodeGame_iff ..).mp h⟩
        exact False.elim (Bool.false_ne_true (e.symm.trans this))
    rw [answer,no]
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),(initial (fail (core M) y)).1⟩
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e,AlphabetLift.initial] at y
    obtain ⟨x,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨u,l,j,s,g⟩ := canonical (P := P) x (ops x)
    exact ⟨_,Nat.add_le_add le l,(initial (pass y g)).1⟩

end ATL.Complexity.IndexedDecision
