import ATL.Encoding.RelationScriptCorrect

namespace ATL.Encoding.Listed.Relation.VM.Script
open Forward Stack

def doOp (a : Bank Op) : Cmd := .act fun _ => a

theorem once {a : Bank Op} {x y : Data} (h : applyOps x a = y) :
    Runs (doOp a) x y 1 := h ▸ Runs.act _ _

theorem readOp {f : Heads → Bank Op} {x y : Data} (h : applyOps x (f (top x)) = y) :
    Runs (.act f) x y 1 := h ▸ Runs.act _ _

theorem chain {a b x z t u} (y : Data) (h : Runs a x y t) (g : Runs b y z u) :
    Runs (a ⋄ b) x z (t+u) := .seq h g

def emitBit (b : Bool) := doOp {idle with out := .push b}

def lit (b : Bool) := emitBit true ⋄ emitBit false ⋄ emitBit b
def gate (b : Bool) := emitBit true ⋄ emitBit true ⋄ emitBit false ⋄ emitBit b

theorem writeLit (x : Data) (b : Bool) :
    Runs (lit b) x {x with out := b::false::true::x.out} 3 :=
  .seq (.act _ _) (.seq (.act _ _) (.act _ _))

theorem writeGate (x : Data) (b : Bool) :
    Runs (gate b) x {x with out := b::false::true::true::x.out} 4 :=
  .seq (.act _ _) (.seq (.act _ _) (.seq (.act _ _) (.act _ _)))

def swap {α : Type} (x : Bank α) : Bank α := {x with left := x.right,right := x.left}

def mirror : Cmd → Cmd
  | .act f => .act fun h => swap (f (swap h))
  | .seq a b => .seq (mirror a) (mirror b)
  | .loop f a => .loop (fun h => f (swap h)) (mirror a)

theorem reflectRun {s : Cmd} {x y : Data} {t : Nat} (h : Runs s x y t) :
    Runs (mirror s) (swap x) (swap y) t := by
  induction h with
  | act => exact .act _ _
  | seq _ _ a b => exact .seq a b
  | stop h => exact .stop h
  | more h _ _ a b => exact .more h a b

end ATL.Encoding.Listed.Relation.VM.Script
