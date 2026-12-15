import ATL.Complexity.FenceLookup

/-! Restore the left neighbour first. After stepping over the
current field tag, restore the right neighbour and stop there. -/
namespace ATL.Complexity.FenceExit
open Encoding DecisionLink FieldCell FieldBoundary RegionPass FieldPlan TickPath

def machine (b : Bool) : Machine 4 864 where
  start := 0
  answer p := if p == 3 then some b else none
  transition p x :=
    match p.val with
    | 0 => if (read x).2 == AtomRegister.fence then ⟨1,restore x,.right⟩ else ⟨0,x,.right⟩
    | 1 => ⟨2,x,.right⟩
    | _ => if (read x).1.tag == .plain then ⟨2,x,.right⟩ else ⟨3,restore x,.stay⟩

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (a : Layer) (b : Bool)

theorem toLeft (h : Window q j a) (pos : 0 < j) (cap : j ≤ w.length) (i : Fin q) :
    Path (machine b) ⟨0,HitField.top q+i.val+1,ready w r j a⟩ (j+q-i.val-1)
      ⟨1,j,half w r j a⟩ := by
  let k := HitField.top q+i.val+1
  have e : prior j = j-1 := rfl
  have l : HitField.top q ≤ k ∧ k ≤ 0 := by unfold k HitField.top; omega
  have := width q j
  have p : Path (machine b) ⟨0,k,ready w r j a⟩ (prior j-k).toNat
      ⟨0,prior j,ready w r j a⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro u t y
    obtain ⟨c,g⟩ := dense w r j u (by omega) (by omega) cap
    rw [plain _ _ _ _ _ (by omega) (by omega),g]
    simp +decide [machine,unpack,AtomRegister.fence]
  have z : Path (machine b) ⟨0,prior j,ready w r j a⟩ 1 ⟨1,j,half w r j a⟩ := by
    have cmd : (machine b).transition 0 (ready w r j a (prior j)) =
        ⟨1,half w r j a (prior j),.right⟩ := by
      have g : (read (ready w r j a (prior j))).2 = AtomRegister.fence := by
        rw [ready,tape,unpack,HitField.tape,RegionTape.write,prior,if_pos rfl]
      simp +decide [machine,g,leftUndo w r j a h]
    have t := FieldLift.write rfl cmd (fun u ne => (away w r j a u ne).symm)
    rw [show prior j+Motion.right.offset = j by simp [Motion.offset]; omega] at t
    exact t
  rw [show j+q-i.val-1 = (prior j-k).toNat+1 by unfold k HitField.top at *; omega]
  exact join p z

theorem toRight (h : Window q j a) :
    Path (machine b) ⟨1,j,half w r j a⟩ (indexWidth q+1)
      ⟨3,edge j q,base w r a⟩ := by
  have p := InputCursor.unchanged (M := machine b) (p := 1) (q := 2) (m := .right) rfl
    (show half w r j a j = _ from rfl) rfl
  have := width q j
  have g : Path (machine b) ⟨2,(j : Int)+1,half w r j a⟩
      (edge j q-(j+1 : Int)).toNat ⟨2,edge j q,half w r j a⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i l u
    simp +decide [machine,tagHalf,h.inside i (by omega) u]
  have z : Path (machine b) ⟨2,edge j q,half w r j a⟩ 1 ⟨3,edge j q,base w r a⟩ := by
    have cmd : (machine b).transition 2 (half w r j a (edge j q)) =
        ⟨3,base w r a (edge j q),.stay⟩ := by
      simp +decide [machine,tagHalf,h.stop,rightUndo w r j a h]
    have t := FieldLift.write rfl cmd (v := base w r a)
      (fun u ne => (outside a (HitField.source w r) (edge j q) .blank u ne).symm)
    simpa [Motion.offset] using t
  rw [show indexWidth q+1 = 1+(edge j q-(j+1 : Int)).toNat+1 by unfold edge at *; omega]
  exact join (join p g) z

theorem call (h : Window q j a) (pos : 0 < j) (cap : j ≤ w.length) (i : Fin q) :
    Call (machine b) (HitField.top q+i.val+1) (ready w r j a)
      (j+q-i.val-1+(indexWidth q+1)) b (edge j q) (base w r a) :=
  ⟨_,join (toLeft w r j a b h pos cap i) (toRight w r j a b h),rfl⟩

end ATL.Complexity.FenceExit
