import ATL.Encoding.RelationStackRouted

/-! Four finite phases for a single grouping row. The menu mask is
restored by Cut. The two generated profile streams have the same order
as the unary destinations. Each phase boundary uses a fixed routing. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Group MenuControl

variable {R : Type} {k p q : Nat}

def rowBank (m l d o : Word) : Data SweepLane :=
  joinData (pack (Cut.st .pick m [] l []).data) (five d o [] [] [])

def toLayer : Plan SweepLane
  | .inl i => match i.val with
    | 0 => (some (.inl 2),.keep)
    | 2 => (none,.push false)
    | _ => (none,.keep)
  | .inr j => (five (some (.inr 0)) (some (.inr 1)) (some (.inl 0)) (some (.inl 1)) none j,.keep)

def toCopies : Plan SweepLane := route fun
  | .inl i => if i.val = 2 then some (.inl 2) else none
  | .inr j => some (.inr j)

def toGather : Plan SweepLane := route fun
  | .inl i => match i.val with
    | 0 => some (.inr 2)
    | 1 => some (.inl 1)
    | 2 => some (.inl 2)
    | 12 => some (.inr 0)
    | 14 => some (.inr 1)
    | _ => none
  | .inr j => if j.val = 0 then some (.inr 3) else none

def endGather : Plan SweepLane := route fun
  | .inl i => match i.val with
    | 0 => some (.inl 0)
    | 1 => some (.inr 0)
    | _ => none
  | .inr j => five (some (.inl 12)) (some (.inl 14)) none none none j

def cutStage (target : R) := routed Cut.prog .pick target toLayer
def layerStage (target : R) := routed Layer.prog .next target toCopies
def copiesStage (target : R) := routed Copies.prog .reverse target toGather
def gatherStage (target : R) := routed Gather.prog .outer target endGather

variable (next : R) (m l d o : Word) (r : GameRow k p q)

def layerBank (s : Word) := joinData (pack (Layer.st .next s [] [false] [] 0 0 0).data)
  (five d o m l [])

def copiesBank (s : Word) := joinData (pack (Copies.st .reverse s [] []).data)
  (five d o m l [])

def gatherBank (rs : List Group.Line) := joinData (pack (Gather.start m rs d o).data)
  (five l [] [] [] [])

theorem cut_run (hm : m.length = k) :
    Transfer (cutStage next) (cutStage next).start
      (rowBank m (input r.menus ++ l) d o) (Cut.time r.menus+2) next
      (layerBank m l d o (input r.menus).reverse) := by
  have g := routed_local Cut.prog next toLayer (five d o [] [] []) (Cut.first m l r.menus hm)
  have e : apply toLayer (joinData (pack (Cut.st .done m [] l (input r.menus).reverse).data)
      (five d o [] [] [])) = layerBank m l d o (input r.menus).reverse := sweep_ext rfl rfl
  rw [e] at g
  exact g

theorem layer_run :
    Transfer (layerStage next) (layerStage next).start
      (layerBank m l d o (input r.menus).reverse) (Layer.duration r.menus+1+2) next
      (copiesBank m l d o (Group.actions (lines r))) := by
  have g := routed_physical Layer.prog next toCopies (five d o m l []) (Rows.generate r.menus)
  have e : apply toCopies (joinData (pack (Layer.done (ActionBits.store r.menus)).data)
      (five d o m l [])) = copiesBank m l d o (Group.actions (lines r)) := by
    rw [Group.generated]
    exact sweep_ext rfl rfl
  rw [e] at g
  exact g

theorem copies_run (rs : List Group.Line) :
    Transfer (copiesStage next) (copiesStage next).start
      (copiesBank m l (destinations rs ++ d) o (Group.actions rs))
      (Copies.time (Group.actions rs)+2) next (gatherBank m l d o rs) := by
  let s := Group.actions rs
  let f := five (destinations rs ++ d) o m l []
  have g := routed_physical Copies.prog next toGather f (Copies.first s)
  have e : apply toGather (joinData (pack (Copies.st .done s [] s).data) f) =
      gatherBank m l d o rs := sweep_ext rfl rfl
  rw [e] at g
  exact g

theorem gather_run (rs : List Group.Line) (ok : Gather.fits m rs) :
    Transfer (gatherStage next) (gatherStage next).start
      (gatherBank m l d o rs) (Gather.time m rs+2) next
      (rowBank m l d (Gather.push (Gather.encoded (groups m rs)) o)) := by
  let v := Gather.push (Gather.encoded (groups m rs)) o
  have g := routed_local Gather.prog next endGather (five l [] [] [] []) (Gather.first m d o rs ok)
  have e : apply endGather (joinData (pack (Gather.finish m d v).data) (five l [] [] [] [])) =
      rowBank m l d v := sweep_ext rfl rfl
  rw [e] at g
  exact g

def rowStage (target : R) :=
  let D := gatherStage target
  let C := splice (copiesStage D.start) D
  let B := splice (layerStage C.start) C
  splice (cutStage B.start) B

def rowSteps :=
  Cut.time r.menus+2 + (Layer.duration r.menus+1+2 +
    (Copies.time (Group.actions (lines r))+2 + (Gather.time m (lines r)+2)))

theorem one_row (hm : m.length = k) :
    Transfer (rowStage next) (rowStage next).start
      (rowBank m (input r.menus ++ l) (destinations (lines r) ++ d) o)
      (rowSteps m r) next (rowBank m l d (Gather.push (Rows.written m r) o)) := by
  let D := gatherStage next
  let C := splice (copiesStage D.start) D
  let B := splice (layerStage C.start) C
  have ok : Gather.fits m (lines r) := fun z h => (Group.width r z h).trans hm.symm
  have g := gather_run next m l d o (lines r) ok
  have f := copies_run D.start m l d o (lines r)
  have e := layer_run C.start m l (destinations (lines r) ++ d) o r
  have a := cut_run B.start m l (destinations (lines r) ++ d) o r hm
  exact splice_run _ _ a (splice_run _ _ e (splice_run _ _ f g))

theorem one_row_time : 2*(rowSteps m r+1) = Rows.time m r+13 := by
  unfold rowSteps Rows.time
  omega

end ATL.Encoding.Listed.Relation.StackSweep
