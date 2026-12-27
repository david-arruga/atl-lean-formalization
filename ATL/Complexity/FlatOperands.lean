import ATL.Complexity.FlatProtocol

/-! The flat syntax guarantees that all required payloads are complete propositional subtrees. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

def operand (f : Tree k p) (u : Word) :=
  ∃ (g : Tree k p) (t : Word), u = putTree g t ∧ windows g t ⊆ windows f [] ∧ Flat.propOnly g.decode

theorem operands {f : Tree k p} (l : flat R f) {u : Word} (h : u ∈ windows f []) (m : maskTag u) :
    operand f (body k u) ∧ (binary u → operand f (rhs k p u)) := by
  have b := (allWindows _ f []).mp ((flat_iff R f []).mpr l) u h m
  obtain ⟨g,t,rfl,d⟩ := inside h
  cases g with
  | next c g | always c g =>
    simp only [body_eq,alwaysBody,plain_eq] at b ⊢
    refine ⟨⟨g,t,rfl,fun _ e => d (List.mem_cons.mpr (.inr e)),b.1⟩,?_⟩
    simp [binary,tagAt,putTree]
  | «until» c g j =>
    simp only [rhs,untilBody,sibling_eq,plain_eq] at b ⊢
    exact ⟨⟨_,_,rfl,fun _ e => d (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl e)))),b.1⟩,
      fun v => ⟨_,_,rfl,fun _ e => d (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr e)))),b.2.2 v⟩⟩
  | _ => simp [maskTag,tagAt,putTree] at m

theorem window {f : Tree k p} {u : Word} (a : operand f u) : u ∈ windows f [] := by
  obtain ⟨g,t,rfl,d,_⟩ := a
  exact d (atRoot ..)

end ATL.Complexity.FlatSAT.Temporal
