import ATL.Complexity.HardEmitSeed

/-! Full one-player stream. The executable path uses bit consumers,
bounded loops and fixed machine tables, without constructing a syntax tree. -/
namespace ATL.Complexity.HardStream
open HardPrefix HardLoop HardNames HardField Encoding ClaimGame
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)
open HardEmitField HardEmitStep HardEmitTable HardRules
variable (M : Machine n a) (N : Names n a p) (d : Nat) (w : Word)

def rules :=
  let zero := matchBits emit N.time d 0
  pair emit (unique emit N)
    (pair emit (arrow emit zero (HardEmitSeed.seed emit M N d w))
      (arrow emit (inv emit zero)
        (pair emit (tick emit N.time d) (pair emit (offsets emit N d) (table emit M N)))))

def body :=
  pair emit (fill emit N.time d true)
    (pair emit (accept emit M N) (global emit (rules emit M N d w)))

def write (k : Nat) (z : σ) :=
  let width := (w.length+2)^k+w.length+2
  body emit M (names n a width) width w
    (Stream.header emit (count n a width) (Stream.header emit 1 z))

theorem rules_ok : Writes emit (rules emit M N d w) (rule M N d w) :=
  conjunction (unique_ok emit N)
    (conjunction (implies (match_ok emit _ _ _) (HardEmitSeed.seed_ok emit M N d w))
      (implies (negative (match_ok emit _ _ _))
        (conjunction (tick_ok emit _ _) (conjunction (offsets_ok emit N d) (table_ok emit M N)))))

theorem body_ok : Writes emit (body emit M N d w) (formula M N d w) :=
  conjunction (deadline emit _ _)
    (conjunction (accept_ok emit M N) (alwaysAll (rules_ok emit M N d w)))

theorem header (j : Nat) (rest : Word) (z : σ) :
    (putHeader j rest).foldl emit z = rest.foldl emit (Stream.header emit j z) := by
  rw [Stream.header_eq,← List.foldl_append,← putHeader_append,List.nil_append]

theorem exactStream (k : Nat) (z : σ) :
    write emit M w k z = (HardWriter.target M k w).foldl emit z := by
  unfold HardWriter.target HardWord.output encodeFormula putFormula HardWord.input
  rw [header,header]
  exact (body_ok emit M (names n a _) _ w _ []).symm

end ATL.Complexity.HardStream
