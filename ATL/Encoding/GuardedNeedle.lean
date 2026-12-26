import ATL.Encoding.GuardedSparse
import ATL.Encoding.GuardedProbe

/-! A family of constant-signature games in which reading a named
menu is necessary. A true test at the root leads to the labelled
state. Without that action, the root must loop. Double negations
permit arbitrary guard-size thresholds independently of the menu. -/
namespace ATL.Encoding.Guarded.Sparse.Needle
open Probe

def padding : Nat → Guard 1
  | 0 => .atom 0 0
  | n+1 => .neg (.neg (padding n))

theorem padding_size (r : Nat) : (padding r).size = 2*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [padding,Guard.size,ih]; omega

theorem padding_eval (r : Nat) (i : Fin 1 → Nat) :
    (padding r).eval i = true ↔ i 0 = 0 := by
  induction r with
  | zero => exact beq_iff_eq
  | succ r ih => simpa only [padding,Guard.eval,Bool.not_not] using ih

def singleton : Menu := ⟨[1],by decide,by decide⟩
def root (r : Nat) (m : Menu) : Named 1 1 2 :=
  ⟨#v[false],fun _ => m,⟨[(padding r,1)],0⟩⟩
def leaf : Named 1 1 2 := ⟨#v[true],fun _ => singleton,⟨[],1⟩⟩
def rows (r : Nat) (m : Menu) (s : Fin 2) := if s = 0 then root r m else leaf
def exampleGame (r : Nat) (m : Menu) : Source :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,0,rows r m⟩

theorem printed_size (r : Nat) (m : Menu) :
    printed (exampleGame r m) = 2*r+5 := by
  change 2 + (((padding r).size + 0 + 1) + (1+0)) = _
  rw [padding_size]
  omega

theorem input_size (r : Nat) (m : Menu) :
    units (exampleGame r m) = m.names.length + 2*r+8 := by
  change 1 + 1 + 2 + ((m.names.length+0+((padding r).size+0+1)) + (1+1+0)) = _
  rw [padding_size]
  omega

def test : Formula (Fin 1) (Fin 1) := .next (fun _ => True) (.atom 0)

theorem at_root (r : Nat) (m : Menu) :
    (model (rows r m)).Satisfies test 0 ↔ 0 ∈ m.names := by
  rw [test,Model.satisfies_next_iff_cpre]
  constructor
  · intro win
    obtain ⟨a,h⟩ := win
    let j := fun i => a i trivial
    have e := h j (fun _ _ => rfl)
    change (model (rows r m)).label
      (if (padding r).eval (fun i => (j i).val) then 1 else 0) 0 at e
    split at e
    · rename_i hit
      have u : (j 0).val = 0 := (padding_eval r _).mp hit
      exact u ▸ (show (j 0).val ∈ m.names from (j 0).property)
    · exact False.elim (Bool.false_ne_true e)
  · intro h
    let a : m.Action := ⟨0,h⟩
    refine ⟨fun _ _ => a,?_⟩
    intro j e
    have t : (j 0).val = 0 := congrArg Subtype.val (e 0 trivial)
    have hit := (padding_eval r (fun i => (j i).val)).mpr t
    change (model (rows r m)).label
      (if (padding r).eval (fun i => (j i).val) then 1 else 0) 0
    rw [if_pos hit]
    rfl

theorem everywhere (r : Nat) (m : Menu) :
    (∀ s, (model (rows r m)).Satisfies test s) ↔ 0 ∈ m.names := by
  refine ⟨fun h => (at_root r m).mp (h 0),fun h s => ?_⟩
  have e : s = 0 ∨ s = 1 := by omega
  rcases e with e | e
  · exact e.symm ▸ (at_root r m).mpr h
  · subst s
    rw [test,Model.satisfies_next_iff_cpre]
    exact ⟨fun _ _ => singleton.name ⟨0,by decide⟩,fun _ _ => rfl⟩

end ATL.Encoding.Guarded.Sparse.Needle
