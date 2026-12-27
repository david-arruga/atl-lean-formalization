import ATL.Complexity.MarkerSourcePort

namespace ATL.Complexity.Marker.Tests
open HardLogic HardFragment Encoding

def G : Graph Unit 2 := ⟨fun _ _ => True,fun _ i => i = 1,fun _ => ⟨(),trivial⟩⟩

example : sat (tagged G) (.inl ()) (ex (depth 2)) := (label G () 1).mp rfl
example : ¬sat (tagged G) (.inl ()) (ex (depth 1)) :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) ((label G () 0).mpr h)
example : ¬sat (tagged G) (.inr 1) real := realRight G _
example : ¬sat (tagged G) (.inr 0) (depth 2) := by rw [depthRight]; decide
example : sat (tagged G) (.inr 1) (depth 0) := (depthRight ..).mpr rfl

def source : F 2 := ag (both (.atom 1) (ax (.neg (.atom 0))))
example : writer (SerialHardness.code source) = SerialHardness.code (reduce source) :=
  exactCode source ⟨trivial,trivial⟩
example : one (writer (SerialHardness.code source)) ↔ CTL.FiniteSatisfiable source :=
  (correctness _).trans (SerialHardness.canonical _ ⟨trivial,trivial⟩)
example : writer [] = [false] := reject fun h => Bool.false_ne_true ((passed_iff _).mpr h).1
example : ¬ Single.language 1 (SerialHardness.code source) := by
  intro h
  have t := (Single.headers 1 ⟨1,2,source.toInput⟩).mp h.1
  exact (by decide : 2 ≠ 1) t.2

#guard (start (0 : Fin 2)).val == 2
#guard (down (start (1 : Fin 2))).val == 2
#guard (down (0 : Fin 4)).val == 0
#guard (leaf 1).length == (leaf 0).length + tick.length
#guard lead ++ bits (map source) == SerialHardness.code (reduce source)

example (k : Nat) : Single.direct k (SerialHardness.code source) = SerialMaps.wide k (reduce source) :=
  Single.direct_eq k source ⟨trivial,trivial⟩

end ATL.Complexity.Marker.Tests
