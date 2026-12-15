import ATL.Complexity.LabelLookup

/-! No internal mark can terminate a field early. A genuine instruction
ends at a marked start or at the right blank. -/
namespace ATL.Complexity.TagSpan
open Encoding Instructions OpPositions ProgramIndex

variable {k p : Nat}

def Bounds (is : List Nat) (n i d : Nat) :=
  i+d ≤ n ∧ (i+d = n ∨ i+d ∈ is) ∧ ∀ j ∈ is, i < j → i+d ≤ j

theorem limits (u : Word) (ops : List (Op k p)) (i : Nat) (o : Op k p) (r : Word)
    (mem : i ∈ starts u.length ops) (e : (u ++ bits ops).drop i = put o r) :
    Bounds (starts u.length ops) (u ++ bits ops).length i (put o []).length := by
  induction ops generalizing u with
  | nil => simp [starts] at mem
  | cons a xs ih =>
    rw [starts] at mem ⊢
    rw [show bits (a :: xs) = put a (bits xs) from rfl] at e ⊢
    rcases List.mem_cons.mp mem with rfl | m
    · rw [List.drop_left] at e
      have eq := congrArg (Instructions.read k p) e
      rw [read_put,read_put] at eq
      cases eq
      rw [OpPositions.append o (bits xs),List.length_append,List.length_append]
      refine ⟨by omega,?_,?_⟩
      · cases xs with
        | nil => left; rfl
        | cons b ys => right; simp [starts]
      · intro j h l
        rcases List.mem_cons.mp h with rfl | g
        · omega
        · exact ((ordered _ _).2 j g).1
    · have ge := ((ordered _ _).2 i m).1
      rw [OpPositions.append a (bits xs),← List.append_assoc] at e ⊢
      rw [← List.length_append] at m ⊢
      obtain ⟨le,z,g⟩ := ih _ m e
      refine ⟨le,z.imp id (fun h => List.mem_cons_of_mem _ h),?_⟩
      intro j h l
      rcases List.mem_cons.mp h with rfl | t
      · omega
      · exact g j t l

theorem indexed (x : GameInput) (i : Nat) (o : Op x.players.val x.atoms.val) (r : Word)
    (mem : i ∈ startsAt x) (e : (encodeGame x).drop i = put o r) :
    Bounds (startsAt x) (encodeGame x).length i (put o []).length := by
  have eq : encodeGame x = data x ++ bits (code x.formula) := by
    rw [ProgramIndex.split,bits,same_bits]; rfl
  rw [eq] at e ⊢
  exact limits _ _ i o r mem e

end ATL.Complexity.TagSpan
