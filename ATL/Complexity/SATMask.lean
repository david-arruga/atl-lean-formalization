import ATL.Complexity.SATLiteral

/-! Mask equality by comparing exactly the cells between a temporal
tag and its first child. The width is supplied by the input. -/
namespace ATL.Complexity.SATMask
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATIntervals SATLiteral

variable {x : FormulaInput} {p : Pins} {A D : Program} {i j c d : Nat}
local notation "B" => List.length (encodeFormula x)
local notation "F" => InputFormula x.players x.atoms

def test (A D : Program) := SATWindow.test (offset A) (offset D) (down A) (down D)

theorem part {f : F} (u : At x i f) (lo : 3+x.players ≤ (payload f).length) :
    SATEqual.part (encodeFormula x) (i+3) (i+(3+x.players)) = mask x.players (payload f) := by
  obtain ⟨r,e⟩ := u.2
  rw [SATEqual.part,← List.drop_drop,e,show i+(3+x.players)-(i+3) = x.players by omega,
    show putTree f r = payload f ++ r by rw [payload,← putTree_append,List.nil_append],
    List.drop_append_of_le_length (by omega),List.take_append_of_le_length
      (by rw [List.length_drop]; omega)]
  rfl

theorem wide {f : F} {k : Kind} (h : k ∈ kinds (payload f))
    (gen : k = .step ∨ k = .negStep) : 3+x.players ≤ (payload f).length := by
  cases f <;> rcases gen with rfl | rfl <;> simp [kinds,payload,putTree] at h ⊢ <;> omega

theorem compare {f g : F} {z : Vector Bool x.players} {k : Kind}
    (hi : Hits x p A i c) (hj : Hits x p D j d)
    (u : At x i (.next z f)) (v : At x j g)
    (h : k ∈ kinds (payload g)) (gen : k = .step ∨ k = .negStep) :
    Tests x p (test A D) (z.toList == mask x.players (payload g))
      (cost B (c+3) (d+3) (c+(B+1)) (d+(B+1))) := by
  have a := SATWindow.compare (shift hi u) (shift hj v) (hi.child (nextChild u).1)
    (hj.child (temporal v h gen)) (by omega) (by omega)
  rw [part u (by simp [payload,putTree]; omega),part v (wide h gen),
    show mask x.players (payload (.next z f)) = z.toList by
      simp [mask,payload,putTree]] at a
  exact a

theorem split {g : F} {k : Kind} (h : k ∈ kinds (payload g))
    (gen : k = .step ∨ k = .negStep) (z : Vector Bool x.players) (f : F) :
    (payload (.next z f) == render x.players (payload g) .step) =
      (z.toList == mask x.players (payload g) && payload f == payload g) := by
  have len : z.toList.length = (mask x.players (payload g)).length := by
    have := wide h gen
    simp [mask]; omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.and_eq_true]
  change nextTag ++ (z.toList ++ payload f) = nextTag ++ _ ↔ _
  rw [List.append_cancel_left_eq]
  exact ⟨fun e => List.append_inj e len,fun ⟨a,b⟩ => by rw [a,b]⟩

end ATL.Complexity.SATMask
