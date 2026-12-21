import ATL.Model.RelationVolume

/-! Compare the actual evaluator on five-state games with an independent
two-by-two test of the quantifier order, for all four coalitions. -/
namespace ATL.Checks.RelationMatrix
open RelationCheck

def leaf (i j : Nat) : Fin 5 := ⟨1 + 2*(i%2) + j%2,by omega⟩

def game (n : Nat) : FiniteCGS 2 5 1 where
  players_pos := by decide
  moveCount _ _ := 2
  moves_pos _ _ := by intros; decide
  label s _ := s.val > 0 ∧ n.testBit (s.val-1) = true
  transition s j := if s = 0 then leaf (j 0).val (j 1).val else s

def table (n m : Nat) := prepare (game n) (fun a => m.testBit a.val)
  (fun s a => by unfold game; dsimp; infer_instance)

def bits := [0,1]

def outcome (n m a b i j : Nat) :=
  n.testBit (2*(if m.testBit 0 then a else i)+(if m.testBit 1 then b else j))

def expected (n v m : Nat) :=
  bits.all fun a => bits.all fun b =>
    bits.any fun c => bits.any fun d =>
      bits.all fun i => bits.all fun j =>
        bits.any fun u => bits.any fun w =>
          outcome n m a b u w == outcome v m c d i j

def test (n v m : Nat) (back : Bool) :=
  let D := compute (table n m) (table v m) back 25
  let want := expected n v m && (!back || expected v n m)
  get D 0 0 == want && total D == 25*directions back*20*20

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun n => (List.range 16).all fun v =>
  (List.range 4).all fun m => [false,true].all (test n v m)

/- The complement separates two games that agree for the row player. -/
/-- info: (true, false) -/
#guard_msgs in
#eval (answer (table 5 1) (table 9 1) true 0 0, answer (table 5 2) (table 9 2) true 0 0)

def loop : Table 1 1 := ⟨#v[#v[true]],#v[[[0]]]⟩
def twice : Table 1 1 := ⟨#v[#v[true]],#v[[[0,0],[0,0]]]⟩
def duplicate (Y : Table 1 1) := cell (compute loop Y true 1) 0 0

/-- info: (true, 2, true, 8) -/
#guard_msgs in
#eval ((duplicate loop).result,(duplicate loop).reads,(duplicate twice).result,(duplicate twice).reads)

end ATL.Checks.RelationMatrix
