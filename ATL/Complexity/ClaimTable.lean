import ATL.Complexity.ClaimIndex
import ATL.Model.Bisimulation
import ATL.Model.FiniteTurnBased
import ATL.Encoding.GameInput

/-! Transport state-dependent moves along explicit numberings. -/
namespace ATL.Complexity

namespace Numbering
variable {k p q : Nat} {S : Type} (A : Model (Fin k) S (Fin p))
    (states : Numbering S q) (count : S → Fin k → Nat)
    (codes : ∀ s i, Numbering (A.Action s i) (count s i)) (pos : 0 < k)
include codes in
private theorem count_pos (s : S) (i : Fin k) : 0 < count s i := by
  obtain ⟨v⟩ := A.actionNonempty s i
  exact Nat.zero_lt_of_lt ((codes s i).encode v).isLt

def table (pos : 0 < k) : FiniteCGS k q p where
  players_pos := pos
  label j := A.label (states.decode j)
  moveCount j := count (states.decode j)
  moves_pos _ i := count_pos A count codes _ i
  transition j f := states.encode
    (A.next (states.decode j) fun i => (codes (states.decode j) i).decode (f i))

theorem bisimulation :
    Model.AlternatingBisimulation A (table A states count codes pos).toModel
      (fun s j => s = states.decode j) := by
  constructor
  · intro s j h b
    subst s
    rfl
  · intro s j h C m
    subst s
    let d := codes (states.decode j)
    refine ⟨fun i hi => (d i).encode (m i hi),?_⟩
    rintro _ ⟨f,agree,rfl⟩
    refine ⟨_,⟨fun i => (d i).decode (f i),?_,rfl⟩,?_⟩
    · intro i hi
      exact (congrArg (d i).decode (agree i hi)).trans ((d i).decode_encode _)
    · exact (states.decode_encode _).symm
  · intro j s h C m
    subst s
    let d := codes (states.decode j)
    refine ⟨fun i hi => (d i).decode (m i hi),?_⟩
    rintro _ ⟨f,agree,rfl⟩
    refine ⟨_,⟨fun i => (d i).encode (f i),?_,rfl⟩,?_⟩
    · intro i hi
      exact (congrArg (d i).encode (agree i hi)).trans ((d i).encode_decode _)
    · change A.next _ f = states.decode (states.encode
        (A.next _ (fun i => (d i).decode ((d i).encode (f i)))))
      simp

end Numbering

namespace ClaimGame
open Circular Encoding
variable {n a H : Nat} (M : Machine n a) (G : Board n a H)

def numbered : FiniteCGS 2 (stateCount n a H) 1 :=
  Numbering.table (model M G) (states n a H) moves actions (by decide)

theorem numbered_turnBased : (numbered M G).toModel.TurnBased := by
  rw [FiniteCGS.turnBased_iff_moveCount]
  intro j
  refine ⟨owner ((states n a H).decode j),fun p h => ?_⟩
  exact if_neg h

theorem numbered_satisfies (f : Formula (Fin 2) (Fin 1)) (s : Node n a H) :
    (numbered M G).toModel.Satisfies f ((states n a H).encode s) ↔
      (model M G).Satisfies f s :=
  ((Numbering.bisimulation (model M G) (states n a H) moves actions (by decide)).satisfies_iff
    f ((states n a H).decode_encode s).symm).symm

def queryDecisions : query.CoalitionDecisions :=
  (fun i => inferInstanceAs (Decidable (i = 0)),((),()),())

def input : GameInput :=
  fromCGS (numbered M G)
    (fun j _ => inferInstanceAs (Decidable ((states n a H).decode j = .win)))
    ((states n a H).encode .root) query queryDecisions

theorem input_game : (input M G).game = numbered M G :=
  fromCGS_game ..

theorem word_iff :
    modelCheck (encodeGame (input M G)) = true ↔ G.Reports M H true := by
  unfold input
  rw [modelCheck_fromCGS, numbered_satisfies, query_root]

/-- A total map on binary words. Its resource usage is a separate obligation. -/
def instanceAt (k : Nat) (w : Word) : GameInput :=
  input M (M.circle (horizon (bits w.length ((w.length+2)^k))) w)

theorem word_reduction {L : Language} (h : InP L) :
    ∃ k n a : Nat, ∃ D : Machine n a, ∀ w : Word,
      let x := instanceAt D k w
      x.game.toModel.TurnBased ∧ x.formula = InputFormula.encode query queryDecisions ∧
        (modelCheck (encodeGame x) = true ↔ L w) := by
  obtain ⟨k,n,a,D,decides⟩ := h
  refine ⟨k,n,a,D,fun w => ?_⟩
  dsimp only [instanceAt]
  refine ⟨?_,rfl,?_⟩
  · rw [input_game]
    exact numbered_turnBased _ _
  · rw [word_iff]
    exact (decides.explicit_reports w).1

end ClaimGame
end ATL.Complexity
