import ATL.Model.FinitePredecessor
import ATL.Completeness.MoveTable

/-! LMO08, Proposition 3.2. Quantify over two full profiles. The
first is restricted to the coalition. The second need only agree
where that coalition bit is set. Only the queried row has equal arity.
The first player varies fastest in this numbering. -/
namespace ATL.CPreCircuit
open MoveTable
variable {k q p r : Nat}

def Guarantees (hp : 0 < p) (C : Fin k → Bool) (S : Fin q → Bool)
    (t : Fin (p^k) → Fin q) : Prop :=
  ∃ i : Fin (p^k), ∀ j : Fin (p^k),
    (∀ a, C a = true → profileOfIndex hp j a = profileOfIndex hp i a) → S (t j) = true

variable (G : FiniteCGS k q r) (s : Fin q) (e : ∀ a, G.moveCount s a = p)

def unpack (j : Fin k → Fin p) (a : Fin k) := Fin.cast (e a).symm (j a)
def pack (j : (a : Fin k) → Fin (G.moveCount s a)) (a : Fin k) := Fin.cast (e a) (j a)

theorem unpack_pack (j : (a : Fin k) → Fin (G.moveCount s a)) :
    unpack G s e (pack G s e j) = j := by
  funext a
  exact Fin.ext rfl

def table (hp : 0 < p) (i : Fin (p^k)) : Fin q :=
  G.transition s (unpack G s e (profileOfIndex hp i))

theorem guarantees_iff (hp : 0 < p) (C : Fin k → Bool) (S : Fin q → Bool) :
    Guarantees hp C S (table G s e hp) ↔
      G.toModel.cpre (fun a => C a = true) (fun u => S u = true) s := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨fun a _ => unpack G s e (profileOfIndex hp i) a,fun j agrees => ?_⟩
    have u := h (childIndex (pack G s e j)) (fun a ha => by
      rw [profile_index]
      have z := congrArg (fun x : Fin (G.moveCount s a) => x.val) (agrees a ha)
      exact Fin.ext z)
    rw [table,profile_index,unpack_pack G s e j] at u
    exact u
  · rintro ⟨m,win⟩
    obtain ⟨j,h⟩ := G.toModel.toGame.exists_completion _ _ m
    refine ⟨childIndex (pack G s e j),fun i hi => win (unpack G s e (profileOfIndex hp i)) ?_⟩
    intro a ha
    have b := hi a ha
    rw [profile_index] at b
    exact (congrArg (Fin.cast (e a).symm) b).trans
      ((congrFun (unpack_pack G s e j) a).trans (h a ha))

theorem agrees_executable (hp : 0 < p) (C : Fin k → Bool) (S : Fin q → Bool) :
    Guarantees hp C S (table G s e hp) ↔ G.cpreBool C S s = true :=
  (guarantees_iff G s e hp C S).trans (G.cpreBool_correct C S s).symm

end ATL.CPreCircuit
