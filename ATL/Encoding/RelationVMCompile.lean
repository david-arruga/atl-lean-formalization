import ATL.Encoding.RelationVMSource

namespace ATL.Encoding.Listed.Relation.VM
open Validation.Consumer Forward

def assemble (x y : Bare.Game) (m : Vector Bool x.players.val) (back : Bool) : Option Word :=
  if hk : y.players.val = x.players.val then
    if hp : y.atoms.val = x.atoms.val then
      let f := fun i : Fin x.players.val => m[i.val]
      let g := fun i : Fin y.players.val => f (Fin.cast hk i)
      let right : RelationCheck.Table y.states.val x.atoms.val := hp ▸ gameTable y g
      some (program (gameTable x f) right back x.start y.start)
    else none
  else none

/-- Functional writer. The first stage has already validated both
translations. Their query-free words share the same two arities. -/
def compile (l r m : Word) (back : Bool) : Option Word := do
  let x ← Validation.Consumer.decodeGame l
  let y ← Validation.Consumer.decodeGame r
  let (v,[]) ← readMask x.players.val m | none
  assemble x y v back

def generate {K : Nat} (s : Validation.State K) (back : Bool) : Option Word :=
  match s with
  | .pass l r m => compile (extract l) (extract r) (extract m) back
  | _ => none

theorem onPass (K : Nat) (z : Instance) (back : Bool) :
    generate (K := K) (Validation.success z) back = some (code z back) := by
  simp only [generate,Validation.success,Validation.translated,extract_eq]
  unfold compile Wire.Pull.Project.Model.result
  rw [decodedGame,decodedGame]
  have e : readMask (Bare.projectGame (source (lhs z)).target).players.val z.mask.toList =
      some (z.mask,[]) := (readMask_iff ..).mpr (by simp; rfl)
  simp only [bind,Option.bind_some]
  rw [e]
  change assemble (image (source (lhs z))) (image (source (rhs z))) z.mask back = _
  unfold assemble
  erw [dif_pos rfl,dif_pos rfl]
  rfl

theorem writer (K : Nat) (w : Word) (back : Bool) :
    generate (Validation.finish K w) back = (Validation.permitted K w).map (fun z => code z back) := by
  unfold Validation.finish
  cases Validation.permitted K w with
  | none => rfl
  | some z => exact onPass K z back

theorem program_iff (K : Nat) (w : Word) (back : Bool) (u : Word) :
    generate (Validation.finish K w) back = some u ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z ∧ code z back = u := by
  rw [writer,Option.map_eq_some_iff]
  simp only [Validation.permitted_iff,and_assoc]

theorem sizeOnWords (K : Nat) (w : Word) (back : Bool) (u : Word)
    (h : generate (Validation.finish K w) back = some u) :
    u.length ≤ budget (scale K w.length) := by
  obtain ⟨z,rfl,hk,_,rfl⟩ := (program_iff ..).mp h
  exact Nat.le_trans (sizes z back K hk).1 (sizes z back K hk).2

end ATL.Encoding.Listed.Relation.VM
