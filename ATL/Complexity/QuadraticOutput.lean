import ATL.Complexity.RootIndex

/-! Append fields to a transducer that has reached the initialized bank.
Each call returns the entire tape, cursor positions and peak space. -/
namespace ATL.Complexity.QuadraticOutput
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream Encoding StateCount

variable {s c k : Nat} {w : Word} {t : Tape} {peak : Nat} {xs : Word}

def Done (T : Transducer s 1) (c k : Nat) (w : Word) (t : Tape) (peak : Nat) (xs : Word) :=
  ClaimInit.Ready c k w t 0 0 ∧ ∃ d, T.FirstHalt w d ∧
    T.output w d = xs ∧ (T.run w d).input = 0 ∧ (T.run w d).head = offset c 4 w ∧
    (T.run w d).tape = t ∧ T.space w d = peak

variable {T : Transducer s 1}

theorem Done.fixed (h : Done T c k w t peak xs) (ys : Word) :
    Done (T.chain (FixedOutput.machine 1 ys)) c k w t peak (xs ++ ys) := by
  obtain ⟨r,d,f,o,i,p,u,l⟩ := h
  obtain ⟨g,e,b,a⟩ := FixedOutput.chain_word ys f
  rw [o] at e
  exact ⟨r,_,g,e,by rw [a]; exact i,by rw [a]; exact p,by rw [a]; exact u,b.trans l⟩

def unary (N : Transducer s 1) (k : Nat) (P : Quadratic) :=
  (N.chain (P.code k).runOn).chain (UnaryOutput.machine 1)

theorem Done.unary (h : Done T c k w t peak xs) (P : Quadratic)
    (fit : P.eval (deadline k w.length) < 2^widthAt c w) :
    Done (QuadraticOutput.unary T k P) c k w t peak
      (xs ++ putHeader (P.eval (deadline k w.length)) []) := by
  obtain ⟨r,d,f,o,i,p,u,l⟩ := h
  obtain ⟨ds,len,val,run⟩ := P.load 0 r fit
  obtain ⟨b,hb,eq,out,space⟩ := run.chain_run f i p u
  let N := T.chain (P.code k).runOn
  have valid : Valid c 5 w (N.run w b).tape := by
    unfold N
    rw [eq]
    exact r.counters.valid.replace ⟨3,by decide⟩ ds len
  have stored : Stores (N.run w b).tape (offset c 3 w) ds := by
    unfold N
    rw [eq]
    exact stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  obtain ⟨v,_,halt,pos,home,tape,word,bound⟩ :=
    UnaryOutput.header_run hb (by rw [eq]; rfl : (N.run w b).head = offset c 4 w)
      (by decide : 3 < 4) (by decide) valid len stored
  rw [eq,RegisterLoop.cleared] at tape
  change _ = layout _ _ (layout _ ds t) at tape
  rw [RegisterLoop.overwrite _ _ _ _ (len.trans List.length_replicate.symm)] at tape
  rw [out,o,val] at word
  exact ⟨r,v,halt,word,pos.trans (by rw [eq]; rfl),home,tape.trans r.counters.scratch,
    bound.trans (space.trans l)⟩

def zeroField (N : Transducer s 1) (k : Nat) (P : Quadratic) :=
  (N.chain (P.code k).runOn).chain RootIndex.scan

theorem Done.zeroField (h : Done T c k w t peak xs) (P : Quadratic)
    (fit : P.eval (deadline k w.length) < 2^widthAt c w) :
    Done (QuadraticOutput.zeroField T k P) c k w t peak
      (xs ++ List.replicate (RootIndex.significant (P.eval (deadline k w.length))) false) := by
  obtain ⟨r,d,f,o,i,p,u,l⟩ := h
  obtain ⟨ds,len,val,run⟩ := P.load 0 r fit
  obtain ⟨b,hb,eq,out,space⟩ := run.chain_run f i p u
  obtain ⟨v,halt,pos,home,tape,word,bound⟩ :=
    RootIndex.chain_scan (xs := ds) (p := offset c 3 w) (t := t) hb
      (by rw [eq,len]; exact stride c 3 w) (by rw [eq]; rfl)
  rw [RootIndex.zeros,DigitScan.zeros,len] at tape
  rw [out,o,val] at word
  exact ⟨r,v,halt,word,pos.trans (by rw [eq]; rfl),home.trans (by rw [eq]; rfl),
    tape.trans r.counters.scratch,bound.trans (space.trans l)⟩

end ATL.Complexity.QuadraticOutput
