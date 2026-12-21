import ATL.Encoding.RelationValidationSpec

/-! A functional reference consumer. Its only inputs are two explicit
pointed CGS words, a mask word and the external mode. No ATS row, proof
of validity, or original word is supplied to the matrix computation. -/
namespace ATL.Encoding.Listed.Relation.Validation.Consumer
open Forward RelationCheck

def decodeGame (w : Word) : Option Bare.Game :=
  match Bare.readGame w with
  | some (g,[]) => some g
  | _ => none

theorem decodedGame (g : Bare.Game) : decodeGame (Bare.bits g) = some g := by
  rw [decodeGame,(Bare.readGame_iff _ g []).mpr (by simp)]

def gameTable (g : Bare.Game) (mask : Fin g.players.val → Bool) : Table g.states.val g.atoms.val :=
  prepare (Bare.attach g).game mask fun s a =>
    inferInstanceAs (Decidable ((g.rows s).labels[a.val] = true))

def check (x y : Bare.Game) (m : Vector Bool x.players.val) (back : Bool) : Option Bool :=
  if hk : y.players.val = x.players.val then
    if hp : y.atoms.val = x.atoms.val then
      let f := fun i : Fin x.players.val => m[i.val]
      let g := fun i : Fin y.players.val => f (Fin.cast hk i)
      let right : Table y.states.val x.atoms.val := hp ▸ gameTable y g
      some (answer (gameTable x f) right back x.start y.start)
    else none
  else none

def solveWords (l r m : Word) (back : Bool) : Option Bool := do
  let x ← decodeGame l
  let y ← decodeGame r
  let (v,[]) ← readMask x.players.val m | none
  check x y v back

def image (x : Source) := Bare.projectGame x.target

theorem onOutput (z : Instance) (back : Bool) :
    solveWords (Wire.Pull.Project.Model.result (source (lhs z)))
      (Wire.Pull.Project.Model.result (source (rhs z))) z.mask.toList back =
    some (answer (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point) := by
  unfold solveWords Wire.Pull.Project.Model.result
  rw [decodedGame,decodedGame]
  have e : readMask (Bare.projectGame (source (lhs z)).target).players.val z.mask.toList = some (z.mask,[]) :=
    (readMask_iff ..).mpr (by simp; rfl)
  simp only [bind,Option.bind_some]
  rw [e]
  change check (image (source (lhs z))) (image (source (rhs z))) z.mask back = _
  unfold check
  erw [dif_pos rfl,dif_pos rfl]
  rfl

theorem correct (z : Instance) (ok : legal z) (back : Bool) :
    solveWords (Wire.Pull.Project.Model.result (source (lhs z)))
      (Wire.Pull.Project.Model.result (source (rhs z))) z.mask.toList back =
    test (pair.bits z) back := by
  rw [onOutput,encoded,solve,(accepted_iff _).mpr ok.1,(accepted_iff _).mpr ok.2]
  rfl

end ATL.Encoding.Listed.Relation.Validation.Consumer
