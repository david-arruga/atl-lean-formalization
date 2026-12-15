import ATL.Complexity.FieldPlan

/-! Enter at the first bit. Skip that tag, cut at the next tag,
return through the field and save the preceding symbol. -/
namespace ATL.Complexity.FenceEntry
open Encoding DecisionLink FieldCell FieldBoundary RegionPass FieldPlan TickPath

def machine : Machine 6 864 where
  start := 0
  answer p := if p == 5 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.right⟩
    | 1 => if (read x).1.tag == .plain then ⟨1,x,.right⟩
      else ⟨2,FieldBoundary.replace .blank x,.left⟩
    | 2 => ⟨if (read x).1.tag == .plain then 2 else 3,x,.left⟩
    | 3 => ⟨4,FieldBoundary.replace AtomRegister.fence x,.left⟩
    | _ => if (read x).2 == .blank then ⟨5,x,.right⟩ else ⟨4,x,.left⟩

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (a : Layer)

theorem outward (h : Window q j a) :
    Path machine ⟨0,j,base w r a⟩ (indexWidth q+1)
      ⟨2,edge j q-1,half w r j a⟩ := by
  have p := InputCursor.unchanged (M := machine) (p := 0) (q := 1) (m := .right)
    rfl (show base w r a j = _ from rfl) rfl
  have := width q j
  have g : Path machine ⟨1,(j : Int)+1,base w r a⟩
      (edge j q-(j+1 : Int)).toNat ⟨1,edge j q,base w r a⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i l u
    simp +decide [machine,base,tape,unpack,h.inside i (by omega) u]
  have z : Path machine ⟨1,edge j q,base w r a⟩ 1 ⟨2,edge j q-1,half w r j a⟩ := by
    apply FieldLift.write (m := .left) rfl
    · rw [half,atSite]
      simp +decide [machine,base,tape,unpack,h.stop]
    · exact outside _ _ _ _
  rw [show indexWidth q+1 = 1+(edge j q-(j+1 : Int)).toNat+1 by unfold edge at *; omega]
  exact join (join p g) z

theorem inward (h : Window q j a) :
    Path machine ⟨2,edge j q-1,half w r j a⟩ (indexWidth q+1)
      ⟨4,prior j-1,ready w r j a⟩ := by
  have := width q j
  have p : Path machine ⟨2,edge j q-1,half w r j a⟩ (edge j q-1-j).toNat
      ⟨2,j,half w r j a⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro i l u
    simp +decide [machine,tagHalf,h.inside i l (by omega)]
  have g : Path machine ⟨2,j,half w r j a⟩ 1 ⟨3,prior j,half w r j a⟩ := by
    apply InputCursor.unchanged (m := .left) rfl (show half w r j a j = _ from rfl)
    simp +decide [machine,tagHalf,h.start]
  have z : Path machine ⟨3,prior j,half w r j a⟩ 1 ⟨4,prior j-1,ready w r j a⟩ := by
    apply FieldLift.write (m := .left) rfl
    · change machine.transition 3 (half w r j a (prior j)) = ⟨4,swap (saved w r j a) (cut w r j) (prior j) AtomRegister.fence (prior j),.left⟩
      rw [atSite]; rfl
    · exact away w r j a
  rw [show indexWidth q+1 = (edge j q-1-j).toNat+1+1 by unfold edge at *; omega]
  exact join (join p g) z

end ATL.Complexity.FenceEntry
