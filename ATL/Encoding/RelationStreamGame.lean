import ATL.Encoding.RelationStreamBatch
import ATL.Encoding.ArrivalBareComparison

namespace ATL.Encoding.Listed.Relation.VM.Streams
open Forward Stack MenuControl

variable (x : Bare.Game)

def rows := (List.finRange x.states.val).map x.rows
def labels := (rows x).flatMap label
def menus := (rows x).flatMap menu
def destinations := (rows x).flatMap dest

theorem packed : Bare.rows (Bare.attach x) = (rows x).flatMap GameRow.bits := by
  simp only [Bare.rows,Slices.parts,rows,List.flatMap_map]
  rfl

def info : Saved :=
  ⟨(putIndex x.start []).reverse,unary x.states.val,unary (indexWidth x.states.val),[]⟩

def start (w : Word) := liftPilot (Pilot.boot w)
def pair := (Pilot.pair x.players.val x.atoms.val).reverse
def setup := Pilot.time (Bare.attach x) + ((pair x).length+1+1)
def time := setup x + elapsed (rows x) + 1

def beginRows (v : Word) :=
  atRow {info x with rows := unary (rows x).length} ((rows x).flatMap GameRow.bits ++ v)
    [] [] [] x.atoms.val x.players.val (indexWidth x.states.val)

theorem load (v : Word) :
    Local.run prog (setup x) (start (Bare.bits x ++ v)) = beginRows x v := by
  have g := Local.segment _ prog _ pilotStep (Bare.pilot (Bare.attach x) v)
  have e : Bare.source (Bare.attach x) = Bare.bits x := Bare.inputBits _
  rw [e] at g
  rw [setup,Local.add,start,g,Local.run]
  have c := clearing (Bare.rows (Bare.attach x) ++ v) (putIndex x.start []).reverse (pair x)
    x.players.val x.atoms.val x.states.val (indexWidth x.states.val)
  unfold beginRows
  rw [show (rows x).length = x.states.val by simp [rows],← packed]
  simp only [Bare.launch,push,List.append_nil]
  exact c

def boundary (v : Word) :=
  atRow (info x) v (destinations x).reverse (menus x).reverse (labels x).reverse
    x.atoms.val x.players.val (indexWidth x.states.val)

def output (v : Word) := {boundary x v with pc := PC.done}

theorem first (v : Word) :
    Local.run prog (time x) (start (Bare.bits x ++ v)) = output x v ∧
    ∀ n, prog.final (Local.run prog n (start (Bare.bits x ++ v))).pc = true ↔ time x ≤ n := by
  have g : Local.run prog (setup x + elapsed (rows x)) (start (Bare.bits x ++ v)) =
      boundary x v := by
    rw [Local.add,load,beginRows,batch]
    simp only [boundary,destinations,menus,labels,push,List.append_nil]
    rfl
  exact Local.halt prog g rfl rfl rfl

theorem physical (v : Word) :
    let a := Local.install (start (Bare.bits x ++ v))
    Local.after prog (2*time x) a = Local.install (output x v) ∧
    ∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ 2*time x ≤ n :=
  Local.physical prog (first x v)

end ATL.Encoding.Listed.Relation.VM.Streams
