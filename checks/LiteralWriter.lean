import ATL.Complexity.LiteralComplete

/-! Inspect the operational result independently of the proposition
semantics. The first example contains a pending falsity outside a
binary subtree. The second keeps the right subtree of U distinct. -/
namespace ATL.Complexity.LiteralMachine.Diagnostic
open Encoding Block.Paper BlockWriter.Primitive SingleArena

abbrev T := InputFormula 3 1
def left : Vector Bool 3 := #v[true,false,true]
def right : Vector Bool 3 := #v[false,true,false]
def a : T := .atom 0
def skew : T := .neg (.neg (.disj (.neg a) (.disj a (.neg a))))
def mixed : T := .until left (.neg (.next right skew)) (.always right (.neg a))

def lit : InputFormula 3 2 := .atom 1
def bot : InputFormula 3 2 := .atom 0
def neg (f : InputFormula 3 2) := InputFormula.disj f bot
def alt (f g : InputFormula 3 2) := InputFormula.disj (neg f) g
def expected := neg (neg (alt (neg lit) (alt lit (neg lit))))
def complex := InputFormula.until left (neg (.next right expected)) (.always right (neg lit))

#guard result (commands a) == [false,false,false,true]
#guard result (commands (.neg a)) == [false,true,false,false,false,false,true,false,false,false,false]
#guard result (commands skew) == putTree expected []
#guard result (commands mixed) == putTree complex []
#guard result (copy (prologue 3) ++ commands mixed) == encodeFormula ⟨3,2,complex⟩
#guard (decodeFormula (result (copy (prologue 3) ++ commands mixed))).isSome
#guard (decodeFormula (result (copy (prologue 3) ++ commands mixed) ++ [false])).isNone

example : writer (encodeFormula ⟨3,1,mixed⟩) = inputWord (raise mixed.decode) :=
  LiteralMachine.exact _ (by decide)

example : writer [] = [false] := reject (fun s => Bool.false_ne_true s.1.1)

example {L : Language} (h : InEXPTIME L) (s : Bool) :
    HardWriter.Reduces L (SingleLiteral.language s (by decide : 0 < 1)) :=
  (SingleLiteral.complete s (by decide : 0 < 1)).2 L h

example {k : Nat} (pos : 0 < k) (s : Bool) :
    HardWriter.Reduces (SingleLiteral.source pos) (SingleLiteral.language s pos) :=
  SingleLiteral.reduction s pos

example {k : Nat} (pos : 0 < k) (f : Expr (Fin k) (Fin 0)) :
    ¬ SingleLiteral.closed (SingleLiteral.image f) ∧
      (printed pos (SingleLiteral.image f) ↔ printed pos f) :=
  ⟨SingleLiteral.occurs _,SingleLiteral.image_sat pos f⟩

end ATL.Complexity.LiteralMachine.Diagnostic
