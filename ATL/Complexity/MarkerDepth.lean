import ATL.Complexity.MarkerGadget

/-! Distinct positive chain lengths separate all letters at once, including letters that do not occur at a given state. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

variable (G : Graph S p)
theorem depthRight (i : Fin (p+2)) (n : Nat) :
    sat (tagged G) (.inr i) (depth n) ↔ i.val = n+1 := by
  induction n generalizing i with
  | zero => simp only [depth,conj,bitRight,neg,realRight,not_false_eq_true,and_true]
  | succ n ih =>
    rw [depth,conj,neg,bitRight,nextRight,ih,down]
    simp only
    omega

theorem label (s : S) (i : Fin p) :
    G.label s i ↔ sat (tagged G) (.inl s) (ex (depth (i.val+1))) := by
  rw [ex_iff]
  constructor
  · exact fun a => ⟨.inr (start i),⟨i,a,rfl⟩,(depthRight ..).mpr rfl⟩
  · rintro ⟨(t|j),b,c⟩
    · rw [depth,conj,neg] at c
      exact (c.1 (bitLeft ..)).elim
    · obtain ⟨l,a,rfl⟩ := b
      rw [depthRight,start] at c
      exact (show l = i by apply Fin.ext; simp at c; omega) ▸ a

theorem invariant (u : Vertex S p) : sat (tagged G) u stable := by
  simp only [stable,guardReal,conj,implies,ex_iff,neg,ax_iff]
  cases u with
  | inl s =>
    obtain ⟨t,a⟩ := G.serial s
    exact ⟨fun _ => ⟨.inl t,a,realLeft G t⟩,fun b => (b (realLeft G s)).elim⟩
  | inr i =>
    refine ⟨fun a => (realRight G i a).elim,?_⟩
    rintro _ (s|j) e
    · exact False.elim e
    · exact realRight G j

theorem link : Link G (tagged G) (fun s t => t = Sum.inl s) := by
  constructor
  · rintro s _ rfl; exact realLeft G s
  · rintro s _ rfl; exact label G s
  · rintro s _ rfl u e; exact ⟨.inl u,e,rfl⟩
  · rintro s _ rfl (u|j) e a
    · exact ⟨u,e,rfl⟩
    · exact (realRight G j a).elim
  · intro _ _ _ u _
    have a := invariant G u
    simp only [stable,guardReal,conj,implies,neg,ax_iff] at a
    exact a.2

end ATL.Complexity.Marker
