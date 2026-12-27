import ATL.Complexity.FlatInterpret

/-! At a masked suffix read the two temporal operands by their actual scanner positions. The second probe is ignored for unary tests. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))

def sense (s : S) (u : Word) : Prop :=
  ∃ (f : Tree k p) (r : Word), readTree k p u = some (f,r) ∧ eval R σ M f s

theorem sense_eq (s : S) (f : Tree k p) (r : Word) :
    sense R σ M s (putTree f r) ↔ eval R σ M f s := by
  simp [sense,readTree_putTree]

def target (u : Word) (v : Nat → S) :=
  watch (kind R k u) (fun i => sense R σ M (v i) (body k u))
    (fun i => sense R σ M (v i) (rhs k p u))

theorem strategic (s : S) {f : Tree k p} {u : Word} (a : u ∈ windows f []) (m : maskTag u) :
    sense R σ M s u ↔ M.Enforces (owner σ u) s (target R σ M u) := by
  obtain ⟨g,t,rfl,_⟩ := inside a
  rw [sense_eq,owner]
  unfold target
  cases g with
  | next c g =>
    have e : kind R k (putTree (.next c g) t) = .step := by simp [kind,modal,tagAt,putTree]
    simp only [member_eq,eval,e,watch,body_eq,sense_eq]
  | always c g =>
    have e : kind R k (putTree (.always c g) t) = .globally := by simp [kind,modal,unaryG,tagAt,putTree]
    simp only [nextMem,eval,e,always_iff,alwaysBody,sense_eq]
  | «until» c g j =>
    simp only [binaryMem,eval,kind_binary,rhs,untilBody,sibling_eq,sense_eq]
    rfl
  | _ => simp [maskTag,tagAt,putTree] at m

end ATL.Complexity.FlatSAT.Temporal
