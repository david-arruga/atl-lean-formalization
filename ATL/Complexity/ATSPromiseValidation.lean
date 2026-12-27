import ATL.Complexity.ATSPromiseInvalid

/-! A single NP query suffices to detect semantic invalidity of
any parsed instance. The extension is unspecified on malformed words. -/
namespace ATL.Complexity.ATSPromise.Invalid
open Encoding Listed ATSRetained ATSVerifier.Family

abbrev Packet := Source × Word
def word (x : Packet) := Wire.encode x.1
def ports := pairs word Prod.snd

theorem parsed : View ports Prod.fst := by
  have t : Family.Emit ports word := Family.input ports (some false)
  obtain ⟨k,p,q,i,r⟩ := fields Prod.fst t
  exact ⟨k,p,q,i,r⟩

theorem invalidExtension :
    ∃ K : Language, InNP K ∧ ∀ s : Source, K (Wire.encode s) ↔ ¬ s.Valid := by
  have t : Family.Emit ports Prod.snd := Family.input ports (some true)
  obtain ⟨b,h,e⟩ := anyRow parsed t
  obtain ⟨V,d,g⟩ := extension word Prod.snd h
  refine ⟨Bounded.projection V 1,⟨V,1,d,fun _ => Iff.rfl⟩,fun s => ?_⟩
  constructor
  · rintro ⟨z,_,a⟩ valid
    obtain ⟨i,u⟩ := (e (s,z)).mp ((g (s,z)).mp a)
    exact unsoundRow _ _ u (valid i)
  · intro l
    obtain ⟨i,u⟩ := Classical.not_forall.mp l
    obtain ⟨z,m,a⟩ := witness (s.rows i) u
    have := ATSQuery.row_budget s i
    exact ⟨z,by rw [Nat.pow_one]; omega,(g (s,z)).mpr ((e (s,z)).mpr ⟨i,a⟩)⟩

end ATL.Complexity.ATSPromise.Invalid
