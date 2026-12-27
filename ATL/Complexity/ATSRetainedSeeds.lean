import ATL.Complexity.ATSRetainedFields
import ATL.Complexity.ATSPrintSizes
import ATL.Complexity.ATSPrintRoot

/-! Inputs to the remaining constructor. Neither the level counter
nor any derived dimensions are required as outputs of that stage. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {s k j e : Nat} {m n : Word → Nat} {t : Word → Word}

inductive Seed where
  | variables | clauses | table

def seeds (m n : Nat) (t : Word) : Stacks Seed Bool
  | .variables => unary m
  | .clauses => unary n
  | .table => t

def rounds (s : Nat) (w : Word) := (w.length+2)^s

def material (s : Nat) (m n : Word → Nat) (t : Word → Word) (w : Word) :=
  Sum.elim (seeds (m w) (n w) (t w)) (fun _ : Unit => unary (rounds s w))

theorem withRounds (h : Generates s k j (fun w => seeds (m w) (n w) (t w))) :
    Generates s k j (material s m n t) :=
  h.pair ((setup s k j).route (fun _ : Unit => some .rounds))

def reads : ATSPrintSizes.Input → Option (Seed ⊕ Unit)
  | .m => some (.inl .variables)
  | .n => some (.inl .clauses)
  | .p => some (.inr ())

theorem arguments (h : Generates s k j (material s m n t)) :
    Generates s k j (fun w => ATSPrintSizes.values (m w) (n w) (rounds s w)) := by
  have g : (fun w => Program.route reads [] (material s m n t w)) =
      (fun w => ATSPrintSizes.values (m w) (n w) (rounds s w)) := by
    funext w i
    cases i <;> rfl
  rw [← g]
  exact h.route reads

theorem charges {N m n p q e : Nat} (h : Fits ((N+2)^e) m n p q) :
    20*(m+n+p+2)^2 ≤ (N+2)^(e*2+7) ∧ 2*q+4 ≤ (N+2)^(e*2+7) := by
  have l := h.total
  have a : m+n+p+2 ≤ 2*(N+2)^e := by omega
  have b := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left a 2)
  rw [Nat.mul_pow,← Nat.mul_assoc] at b
  rw [Nat.pow_add (N+2) (e*2) 7,Nat.pow_mul (N+2) e 2]
  have c := Nat.mul_le_mul_left (((N+2)^e)^2)
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 7)
  have f : (N+2)^e ≤ ((N+2)^e)^2 := Nat.le_self_pow (by decide) _
  constructor <;> omega

def computed (seq : Bool) (s : Nat) (m n : Word → Nat) (t : Word → Word) (w : Word) :=
  Sum.elim (ATSPrintSizes.finish seq (m w) (n w) (rounds s w)).stacks (material s m n t w)

def rootPorts : ATSPrintRoot.Track → Option (ATSPrintSizes.Track ⊕ Seed ⊕ Unit)
  | .size => some (.inl .count)
  | .period => some (.inr (.inr ()))
  | _ => none

theorem root (h : Generates s k j (computed true s m n t))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) (rounds s w)
      ((8*n w+3)*rounds s w)) :
    Generates s k j (fun w (_ : Unit) => unary ((8*n w+3)*(rounds s w-1)+2)) := by
  apply h.bind (e:=e*2+7) ATSPrintRoot.program rootPorts (fun _ => some .result)
  intro w
  have pos : 0 < rounds s w := Nat.pow_pos (by omega)
  obtain ⟨y,path,ok,eq⟩ := ATSPrintRoot.enter rootPorts (computed true s m n t w)
    (8*n w+3) (rounds s w) pos rfl rfl rfl rfl
  exact ⟨y,path.mono (charges (lim w)).2,ok,funext (fun _ => eq)⟩

end ATL.Complexity.ATSRetained
