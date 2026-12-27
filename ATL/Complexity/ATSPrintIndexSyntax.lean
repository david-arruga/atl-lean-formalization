import ATL.Complexity.ATSPrintIndexFields

/-! A finite-control printer for the terminal ATL syntax in both
listed reductions. A fragment pointer ranges over a fixed table of
at most twenty bits. Each mask cycles a unary stack whose length
is the player count minus one. The sequential printer consumes one
counter symbol per layer and restores the counter at exit. -/
namespace ATL.Complexity.ATSPrintIndex.Syntax
open Encoding ATSStack Frame

inductive Part where
  | start | atom | base | a | b | c | d

instance : Listing Part where
  data := [.start,.atom,.base,.a,.b,.c,.d]
  mem i := by cases i <;> simp

def neg : Word := [false,false,true]
def disj : Word := [false,true,false]
def full : Word := [false,true,true,true]
def atom (b : Bool) : Word := [false,false,false,b]

def bits : Part → Word
  | .start => [false,true,true,false]
  | .atom => atom false
  | .base => disj ++ atom false ++ neg ++ atom false
  | .a => [true,false,true,false]
  | .b => neg ++ atom false ++ disj ++ atom true ++ full
  | .c => neg ++ disj ++ neg ++ atom false ++ neg ++ full
  | .d => neg

theorem finite (f : Part) : (bits f).length < 21 := by cases f <;> decide

inductive Pin where
  | count | temp | depth | undo | out
  deriving DecidableEq

instance : Listing Pin where
  data := [.count,.temp,.depth,.undo,.out]
  mem i := by cases i <;> simp

inductive Ctrl where
  | write (f : Part) (n : Fin 21)
  | mask (f : Part)
  | reload (f : Part)
  | loop | restore | done

instance : Listing Ctrl where
  data := [.loop,.restore,.done] ++ (Listing.data (A := Part)).map Ctrl.mask ++
    (Listing.data (A := Part)).map Ctrl.reload ++
    (Listing.data (A := Part × Fin 21)).map (fun p => Ctrl.write p.1 p.2)
  mem q := by
    cases q with
    | write f n => exact List.mem_append_right _ (List.mem_map.mpr ⟨(f,n),Listing.mem _,rfl⟩)
    | mask f | reload f => simp [Listing.mem]
    | _ => simp

def send (f : Part) := Ctrl.write f ⟨(bits f).length,finite f⟩

def resume : Part → Ctrl
  | .start => .done
  | .atom => .mask .start
  | .base | .a => .loop
  | .b => .mask .a
  | .c => .mask .b
  | .d => .mask .c

private def action (q : Ctrl) (count : Op Bool := .stay) (temp : Op Bool := .stay)
    (depth : Op Bool := .stay) (undo : Op Bool := .stay) (out : Op Bool := .stay) :
    Ctrl × Edits Pin Bool :=
  (q,fun | .count => count | .temp => temp | .depth => depth | .undo => undo | .out => out)

def instruction (q : Ctrl) (t : Column Pin Bool) : Ctrl × Edits Pin Bool :=
  match q with
  | .write f ⟨0,_⟩ => action (resume f)
  | .write f ⟨n+1,h⟩ =>
    action (.write f ⟨n,by omega⟩) (out := .push ((bits f)[n]?.getD false))
  | .mask f =>
    if (t .count).isSome then
      action (.mask f) (count := .pop) (temp := .push true) (out := .push true)
    else action (.reload f)
  | .reload f =>
    if (t .temp).isSome then action (.reload f) (count := .push true) (temp := .pop)
    else action (send f)
  | .loop =>
    if (t .depth).isSome then action (send .d) (depth := .pop) (undo := .push true)
    else action .restore
  | .restore =>
    if (t .undo).isSome then action .restore (depth := .push true) (undo := .pop)
    else action .done
  | .done => action .done

def printer (sequential : Bool) : Program Ctrl Pin Bool where
  start := send (if sequential then .base else .atom)
  answer := fun | .done => some true | _ => none
  instruction := instruction
  input := fun _ => none

def syntaxPorts : Ports Pin := ⟨.depth,.out,by decide⟩

def syntaxBase (k : Nat) : Stacks Pin Bool
  | .count => unary k
  | _ => []

abbrev Config := State Ctrl Pin Bool

def cell (q : Ctrl) (k u d v : Nat) (w : Word) : Config :=
  ⟨q,fun
    | .count => unary k | .temp => unary u | .depth => unary d
    | .undo => unary v | .out => w⟩

theorem cell_load (q : Ctrl) (k d : Nat) (w : Word) :
    (⟨q,syntaxPorts.load (syntaxBase k) (unary d) w⟩ : Config) = cell q k 0 d 0 w := by
  apply congrArg (State.mk q)
  funext i; cases i <;> rfl

theorem one {x y : Config} {seq : Bool}
    (c : ((printer seq).tick x).control = y.control)
    (s : ∀ i, ((printer seq).tick x).stacks i = y.stacks i) :
    (printer seq).Path x 1 y := by
  apply Program.Path.step
  generalize (printer seq).tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

end ATL.Complexity.ATSPrintIndex.Syntax
