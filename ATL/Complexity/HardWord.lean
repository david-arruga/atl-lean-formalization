import ATL.Complexity.HardPayload
import ATL.Complexity.SATInput

/-! Exact supplied-signature word, including unary headers and the
one-player coalition field. The model need never be serialized. -/
namespace ATL.Complexity.HardWord
open Encoding HardReduction HardNames ClaimGame
variable {n a : Nat} (M : Machine n a) (w : Word) (e : Nat)
local notation "D" => (e+w.length+2)
local notation "P" => count n a D

def input : FormulaInput := ⟨1,P,(encode M w e).toInput⟩
def output := encodeFormula (input M w e)

theorem parses : SATInput.parse (output M w e) = some (input M w e) :=
  (SATInput.parse_iff ..).mpr ⟨rfl,Nat.zero_lt_succ _⟩

theorem correct : SATInput.language (output M w e) ↔ CTL.FiniteSatisfiable (encode M w e) := by
  rw [← CTL.Formula.finiteSatisfiable_toInput]
  constructor
  · rintro ⟨x,h,hx⟩
    have eq := (decodeFormula_iff _ _).mpr h
    rw [(decodeFormula_iff _ _).mpr (show output M w e = encodeFormula (input M w e) from rfl)] at eq
    cases Option.some.inj eq
    exact hx
  · exact fun h => ⟨input M w e,rfl,h⟩

theorem exactLength : (output M w e).length =
    2 + (P + 1) + (encode M w e).payloadBits (indexWidth P) := by
  simp only [output,encodeFormula_length,input,CTL.Formula.toInput_payloadBits]

def overhead (n a : Nat) := n+a+cellCount n a+tripleCount n a+30
def dimension (n a d : Nat) := 2*d + overhead n a

theorem size : (output M w e).length ≤ 221 * (dimension n a D)^3 := by
  let r := dimension n a D
  have hp : P + 20 ≤ r := by unfold r dimension overhead count; omega
  have hw : indexWidth P + 20 ≤ r := by
    have h : indexWidth P ≤ P := (indexWidth_le_iff ..).mpr
      ⟨by unfold count; omega,Nat.le_of_lt Nat.lt_two_pow_self⟩
    omega
  have h : (encode M w e).payloadBits (indexWidth P) ≤ 220*(r*(r*(indexWidth P+20))) := by
    apply HardPayload.bound (indexWidth P) r M (names n a D) D w <;>
      unfold r dimension overhead <;> omega
  have h₁ := Nat.mul_le_mul_left r (Nat.mul_le_mul_left r hw)
  have h₂ : r ≤ r*(r*r) := by
    have := Nat.mul_le_mul_left r (show 1 ≤ r*r from Nat.mul_pos (by omega) (by omega))
    simpa using this
  rw [exactLength, Nat.pow_succ, Nat.pow_two, Nat.mul_assoc r]
  change _ ≤ 221*(r*(r*r))
  omega

end ATL.Complexity.HardWord
