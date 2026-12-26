import ATL.Complexity.CPreAmbiguity
import ATL.Complexity.CPreLanguage

/-! The two untagged interpretations and an invalid action that
a winning proposal could ignore. Check a full 2 x 2 row exhaustively. -/
namespace ATL.CPreCircuit.Tests
open Ambiguity

#guard (List.range 8).map (raw mask goal left) ==
  [true,false,false,true,true,false,false,false]
#guard (List.range 8).map (raw mask goal left) == (List.range 8).map (raw mask empty right)
#guard (checked 1 3 (by decide : 0 < 2)).eval (raw mask goal left)
#guard !(checked 1 2 (by decide : 0 < 5)).eval (raw mask empty right)
#guard (family (length 1 3 2)).eval (encode mask goal left)
#guard !(family (length 1 2 5)).eval (encode mask empty right)
#guard !(family (length 1 3 2 + 1)).eval (encode mask goal left)
#guard !(family (length 1 3 2 - 1)).eval (encode mask goal left)
#guard !(family 0).eval (fun _ => false)
#guard (family (length 1 1 2)).eval (encode mask (fun _ : Fin 1 => true)
  (fun _ : Fin (2^1) => 0))
#guard !(family (length 1 1 1)).eval (encode mask (fun _ : Fin 1 => true)
  (fun _ : Fin (1^1) => 0))

def bad (i : Nat) := if i ≥ 6 then true else raw mask goal left i
#guard (force 1 3 (by decide : 0 < 2)).eval bad
#guard !(valid 1 3 2).eval bad
#guard !(checked 1 3 (by decide : 0 < 2)).eval bad
#guard !(family (length 1 3 2)).eval (prepend 1 3 2 bad)

def bit (z : Nat) (i : Fin 2) := z.testBit i.val
def row (v : Nat) (i : Fin (2^2)) : Fin 2 := if v.testBit i.val then 1 else 0
def exhaustive :=
  (List.range 16).all fun v => (List.range 4).all fun x => (List.range 4).all fun y =>
    let G := realize (by decide : 0 < 2) (by decide : 0 < 2) (row v)
    (checked 2 2 (by decide : 0 < 2)).eval (raw (bit x) (bit y) (row v)) ==
      G.cpreBool (bit x) (bit y) 0
#guard exhaustive
#guard (checked 2 2 (by decide : 0 < 2)).depth ≤ 8
#guard (checked 2 2 (by decide : 0 < 2)).size ≤ 12*(rawLength 2 2 2+1)^4

#print axioms game_AC0
#print axioms scheduled_AC0
#print axioms family_game
#print axioms no_raw_decoder

end ATL.CPreCircuit.Tests
namespace ATL.CPreCircuit.HeaderCheck

def raw (i : Nat) := decide (i = 1)
#guard header 0 0 0 == [false,false,false]
#guard header 1 2 0 == [true,false,true,true,false,false]
#guard (tag 0 0 0).eval (prepend 0 0 0 raw)
#guard !(tag 1 2 0).eval (prepend 2 1 0 raw)
#guard !(tag 1 2 0).eval (prepend 1 2 1 raw)
#guard !(tag 1 2 1).eval (prepend 1 2 0 raw)
#guard !(tag 1 2 0).eval (prepend 1 1 1 raw)
def body := Net.either (.lit 0 true) (Net.both (.lit 1 true) (.lit 2 false))
#guard body.eval raw
#guard (body.shift (headLen 1 2 0)).eval (prepend 1 2 0 raw)
def suite : Bool :=
  (List.range 4).all fun k => (List.range 4).all fun q => (List.range 4).all fun p =>
    let w := prepend k q p raw
    let d := headLen k q p
    (tag k q p).depth == 2 && (tag k q p).size == d + 1 &&
    (body.shift d).eval w == body.eval raw &&
    (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
      (tag a b c).eval w == (a == k && b == q && c == p)
#guard suite
end ATL.CPreCircuit.HeaderCheck

namespace ATL.CPreCircuit.Tests

private def c (a : Fin 2) := a == 0
private def s (x : Fin 3) := x == 2
private def t : Fin (2^2) → Fin 3 := fun i => if i == 3 then 2 else if i == 1 then 1 else 0
#guard rawLength 2 3 2 == 13
#guard (List.range 13).map (raw c s t) ==
  [true,false,false,false,true,false,false,false,true,false,false,true,false]
#guard !(raw c s t 13)
#guard rawLength 1 1 1 == 3
#guard rawLength 0 1 0 == 2

example : ¬∃ C S t, ∀ i < rawLength 1 3 1,
    true = raw (k := 1) (q := 3) (p := 1) C S t i := by
  intro h
  obtain ⟨a,ha⟩ := (represents 1 3 1 (fun _ => true)).mpr h 0
  have bad : ¬∃ b : Fin 3, ∀ j, true = digit b j := by decide
  exact bad ⟨a,ha⟩

end ATL.CPreCircuit.Tests
