import ATL.Complexity.ATSSNSATAnswers
import ATL.Encoding.GuardedRow
import ATL.Encoding.ListedFields

/-! Source representation for sequential satisfiability. Each literal
has one family tag (local or previous), a fixed-width binary index
within that family, and a sign. An unused binary code is rejected.
Dependency checks occur after all literal fields have been read. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding Guarded

structure Data where
  m : Nat
  n : Nat
  p : Nat
  game : Instance m n p
  positive : 0 < p

/-- A reader consumes an exact prefix. Its charge includes failures. -/
structure Reader (α : Type) where
  bits : α → Word
  run : Word → Bill (Option (α × Word))
  fee : Nat
  exactRead : ∀ w a rest, (run w).out = some (a,rest) ↔ w = bits a ++ rest
  bounded : ∀ w, (run w).cost ≤ fee

variable {m p : Nat}

abbrev Literal (m p : Nat) := Var m p × Bool

def literalBits : Literal m p → Word
  | (.inl i,b) => false :: putIndex i [b]
  | (.inr i,b) => true :: putIndex i [b]

/-- Words contain the header counts and positions. The index width is
available by word bit length. Allocate eight operations per digit for
testing, reading, shifting, accumulating and returning the residual
word. Early failure is charged the whole field. A word shift supplies
each power of two in readIndex. The fixed block includes the two bit
fields, range validation and packaging. -/
def readPart {k : Nat} (tag : Fin k → Var m p) (w : Word) :
    Bill (Option (Literal m p × Word)) :=
  let v := match readIndex k w with
    | some (i,b::rest) => some ((tag i,b),rest)
    | _ => none
  ⟨v,8*indexWidth k+16⟩

theorem readPart_iff {k : Nat} (tag : Fin k → Var m p) (w : Word)
    (l : Literal m p) (r : Word) :
    (readPart tag w).out = some (l,r) ↔
      ∃ i b, l = (tag i,b) ∧ w = putIndex i (b :: r) := by
  constructor
  · simp only [readPart]
    split
    · rename_i i b u e
      rintro h
      cases h
      exact ⟨i,b,rfl,(readIndex_iff ..).mp e⟩
    · simp
  · rintro ⟨i,b,rfl,rfl⟩
    simp [readPart,readIndex_putIndex]

def readLiteral (m p : Nat) : Word → Bill (Option (Literal m p × Word))
  | [] => ⟨none,2⟩
  | false::w => readPart Sum.inl w
  | true::w => readPart Sum.inr w

theorem literal_exact (w : Word) (l : Literal m p) (r : Word) :
    (readLiteral m p w).out = some (l,r) ↔ w = literalBits l ++ r := by
  obtain ⟨a,b⟩ := l
  match w with
  | [] => cases a <;> simp [readLiteral,literalBits]
  | false :: w =>
    cases a <;> cases b <;> simp [readLiteral,readPart_iff,literalBits,← putIndex_append]
  | true :: w =>
    cases a <;> cases b <;> simp [readLiteral,readPart_iff,literalBits,← putIndex_append]

def literal (m p : Nat) : Reader (Literal m p) where
  bits := literalBits
  run := readLiteral m p
  fee := 8*(indexWidth m + indexWidth p)+16
  exactRead := literal_exact
  bounded w := by
    match w with
    | [] => simp only [readLiteral]; omega
    | false::w | true::w => simp only [readLiteral,readPart]; omega

end ATL.Complexity.ATSSNSAT.Input
