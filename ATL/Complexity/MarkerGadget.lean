import ATL.Complexity.MarkerRecover

/-! Share one deterministic countdown across the whole graph. Position zero is a false sink and position one is the unique terminal bit. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

abbrev Vertex (S : Type) (p : Nat) := S ⊕ Fin (p+2)
def start (i : Fin p) : Fin (p+2) := ⟨i.val+2,by omega⟩
def down (i : Fin (p+2)) : Fin (p+2) := ⟨i.val-1,by omega⟩

variable (G : Graph S p)
def edges : Vertex S p → Vertex S p → Prop
  | .inl s,.inl t => G.edge s t
  | .inl s,.inr j => ∃ i, G.label s i ∧ j = start i
  | .inr _,.inl _ => False
  | .inr j,.inr k => k = down j

def tagged : Graph (Vertex S p) 1 where
  edge := edges G
  label s _ := s.elim (fun _ => True) (fun j => j.val = 1)
  serial := by
    rintro (s|i)
    · obtain ⟨t,a⟩ := G.serial s
      exact ⟨.inl t,a⟩
    · exact ⟨.inr (down i),rfl⟩

theorem bitLeft (s : S) : sat (tagged G) (.inl s) bit := trivial
theorem bitRight (i : Fin (p+2)) : sat (tagged G) (.inr i) bit ↔ i.val = 1 := Iff.rfl

theorem realLeft (s : S) : sat (tagged G) (.inl s) real := by
  obtain ⟨t,a⟩ := G.serial s
  exact (conj ..).mpr ⟨bitLeft G s,(ex_iff ..).mpr ⟨.inl t,a,bitLeft G t⟩⟩

theorem realRight (i : Fin (p+2)) : ¬sat (tagged G) (.inr i) real := by
  rw [real,conj,bitRight,ex_iff]
  rintro ⟨l,(s|j),b,c⟩
  · exact False.elim b
  · change j = down i at b
    rw [b,bitRight,down] at c
    simp [l] at c

theorem nextRight (i : Fin (p+2)) (f : F 1) :
    sat (tagged G) (.inr i) (ax f) ↔ sat (tagged G) (.inr (down i)) f := by
  rw [ax_iff]
  refine ⟨fun h => h _ rfl,?_⟩
  rintro h (s|j) e
  · exact False.elim e
  · rw [show j = down i from e]; exact h

end ATL.Complexity.Marker
