import ATL.Complexity.SATVoteBound

/-! A blank auxiliary track exposes the old vector and a zero child mask. -/
namespace ATL.Complexity.SATChildView
open Encoding SATCanvas SATSnapshot SATTypeBits SATBankTape SATTableCounter
open SATReadRows SATMaskTrace DecisionLink

abbrev width := TrackProduct.size space space

def recoverOld (z : Digit) : Digit :=
  if z = .blank then .blank else .input (old z)

def seed (z : Symbol space) : Symbol space :=
  let p := TrackProduct.read 16 SATStamp.size z
  TrackProduct.pack (if room p.2 = 0 then recoverOld p.1 else .blank) p.2

def view := TrackProduct.overlay seed
def pairTape := TrackProduct.joinTape view
def clean (s : Tape space) := TrackProduct.tape s (fun _ => (.blank : Symbol space))

theorem untouched (s : Base) (i : Int) (n : Nat) (w : Word) (a : Ink) (j : Int)
    (h : room (s j) = 0) : paint s i n w a j = a j ∨ paint s i n w a j = .blank := by
  induction n generalizing i w a with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [paint]
    rcases ih (i+1) (w.drop (room (s i))) (put a i (SATChunk.pack (w.take (room (s i))))) with e|e
    · rw [e,put]
      split
      · subst i; rw [h]; exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inr e

theorem restore (v d : Word) (j : Int) : recoverOld (bank v d j) = bits v j := by
  unfold bank bits
  split
  · unfold digit
    cases v[(-4-j).toNat]? with
    | none => rfl
    | some b =>
      cases d[(-4-j).toNat]? with
      | none => rfl
      | some c => cases b <;> cases c <;> rfl
  · rfl

variable (x : FormulaInput) (w v d : Word)

theorem initial : (fun j => seed (atRow x w v d j)) = SATBankRound.ready x v := by
  funext j
  simp only [seed,atRow,SATBankRound.ready,SATTypeBits.tape,frame,board,TrackProduct.tape,
    TrackProduct.unpack]
  have z : paint (output x) (-2) ((encodeFormula x).length+2) (zero (dim x)) (bits v) j = bits v j := by
    by_cases h : j < -2
    · exact before _ _ _ _ _ _ h
    · have eq (n : Nat) (i : Int) (u : Word) (a b : Ink) (e : a j = b j) :
          paint (output x) i n u a j = paint (output x) i n u b j := by
        induction n generalizing i u a b with
        | zero => exact e
        | succ n ih => rw [paint,paint]; apply ih; simp [put,e]
      rw [eq _ _ _ _ SATLayout.clear (by simp [bits,SATLayout.clear,show ¬ j ≤ -4 by omega]),
        dim,← SATSpan.capacity, SATCanvas.clean]
      simp [bits,SATLayout.clear,show ¬ j ≤ -4 by omega]
  rw [z]
  by_cases neg : j < -2
  · rw [before _ _ _ _ _ _ neg,if_pos (SATSpan.empty x j (by omega)),restore]
  · have b : bits v j = .blank := by simp [bits,show ¬ j ≤ -4 by omega]
    rw [b]
    split
    · rename_i h
      rcases untouched (output x) (-2) ((encodeFormula x).length+2) w (bank v d) j h with e|e
      · rw [e,restore,b]
      · rw [e]; rfl
    · rfl

theorem blank : pairTape (atRow x w v d) (SATBankRound.ready x v) = clean (atRow x w v d) := by
  rw [← initial x w v d]
  exact TrackProduct.clean seed _

end ATL.Complexity.SATChildView
