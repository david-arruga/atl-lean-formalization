import ATL.Complexity.ATSSNSATIndex
import ATL.Complexity.ATSSNSATCorrect

/-! MC-011. The sequential game yields a word in the existing ATS
language with two atoms. The formula uses one copy of the previous
formula. No earlier answer or witness is supplied to the writer. -/
namespace ATL.Complexity.ATSSNSAT
open Encoding
variable {m n p : Nat} (x : Instance m n p)

def team (m p : Nat) : Vector Bool (players m p).length :=
  Vector.ofFn fun i => ((players m p).get i).isSome

def full (m p : Nat) : Vector Bool (players m p).length :=
  Vector.replicate _ true

theorem team_eq :
    InputFormula.members (team m p) = fun i => coalition ((directory x).agents.decode i) := by
  funext i
  apply propext
  change (team m p)[i.val] = true ↔ coalition ((players m p).get i)
  simp only [team,Vector.getElem_ofFn,Fin.eta]
  cases (players m p).get i <;> simp [coalition]

theorem full_eq (m p : Nat) : InputFormula.members (full m p) = fun _ => True := by
  funext i
  simp [InputFormula.members,full]

def query (m p : Nat) : Nat → InputFormula (players m p).length 2
  | 0 => .disj (.atom 0) (.neg (.atom 0))
  | t+1 => .until (team m p) (.neg (.atom 0))
      (.disj (.atom 1) (.next (full m p)
        (.neg (.disj (.neg (.atom 0)) (.neg (.next (full m p) (.neg (query m p t))))))))

theorem query_eq (t : Nat) :
    (query m p t).decode = ATSChange.pull (directory x).agents.decode (psi m p t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [query,InputFormula.decode,psi,goal,Formula.conj,ATSChange.pull,
      team_eq x,full_eq,ih]

theorem query_size (m p t : Nat) :
    (query m p t).payloadBits (indexWidth 2) = 14+t*(42+3*(m+p+1)) := by
  induction t with
  | zero => rw [Nat.zero_mul]; rfl
  | succ t ih =>
    simp only [query,InputFormula.payloadBits,ih,players_length]
    change _ = 14+(t+1)*(42+3*(m+p+1))
    have w : indexWidth 2 = 1 := rfl
    rw [Nat.succ_mul t]
    omega

def source (r : Fin p) (t : Nat) : Listed.Source :=
  (directory x).source (players_pos m p) (by decide) (.root r) (query m p t)

theorem legal (r : Fin p) (t : Nat) : (source x r t).Valid :=
  (directory x).valid

def word (r : Fin p) (t : Nat) := Listed.Wire.encode (source x r t)

theorem word_correct (r : Fin p) (t : Nat) (lt : r.val < t) :
    ATSOnWords.Holds (word x r t) ↔ answer x r = true :=
  ((directory x).on_word (players_pos m p) (by decide) (.root r)
    (query m p t) (psi m p t) (query_eq x t)).trans (correct x r t lt)

def reduction (h : 0 < p) := word x ⟨p-1,by omega⟩ p

theorem last_word (h : 0 < p) : ATSOnWords.Holds (reduction x h) ↔ Yes x h :=
  word_correct x _ p (by simp; omega)

end ATL.Complexity.ATSSNSAT
