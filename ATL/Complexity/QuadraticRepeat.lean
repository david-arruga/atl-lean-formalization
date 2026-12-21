import ATL.Complexity.QuadraticOutput
import ATL.Complexity.HardAtomPrint

/-! A consuming countdown for a fixed repeated word. The terminating
zero test emits nothing. Loading a quadratic count first restores the
entire bank on exit. -/
namespace ATL.Complexity.QuadraticOutput
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream Encoding StateCount OutputLoop HardAtomPrint

variable {s c k h lo : Nat} {w : Word} {t u : Tape} {peak : Nat} {xs : Word}
  {i : Position w} {R : Routine}

def repeatArm (ys : Word) (stop : Bool) :=
  if stop then pureFlag true else Control.branch (literal ys) (fun _ => pureFlag false)

def repeatBody (R : Routine) (ys : Word) := Control.branch R (repeatArm ys)

theorem repeat_run {m : Nat} (ys : Word) (tr : RegisterLoop.Trace i lo h R t m u) :
    0 < m ∧ Call i h (RegisterLoop.untilTrue (repeatBody R ys)) t u true
      ((List.replicate (m-1) ys).flatten) := by
  induction tr with
  | last run =>
    exact ⟨by decide,last (branch (repeatArm ys) (quiet run)
      (quiet (pure_exec true (Nat.le_refl h))))⟩
  | @more t v u j run _ ih =>
    have step : Call i h (repeatBody R ys) t v false ys := by
      have arm := branch (fun _ => pureFlag false) (literal_run i h v ys)
        (quiet (pure_exec false (Nat.le_refl h)))
      rw [List.append_nil] at arm
      exact branch (repeatArm ys) (quiet run) arm
    refine ⟨Nat.succ_pos _,?_⟩
    obtain ⟨pos,rest⟩ := ih
    cases j with
    | zero => contradiction
    | succ j =>
      rw [Nat.add_sub_cancel,List.replicate_succ,List.flatten_cons]
      exact more step rest

def repeatCode (k : Nat) (P : Quadratic) (ys : Word) :=
  Control.branch (P.code k) (fun _ =>
    RegisterLoop.untilTrue (repeatBody (InputLookup.step 1) ys))

theorem copies (r : ClaimInit.Ready c k w t 0 0) (P : Quadratic) (ys : Word)
    (fit : P.eval (deadline k w.length) < 2^widthAt c w) (i : Position w) :
    Call i (offset c 4 w) (repeatCode k P ys) t t true
      ((List.replicate (P.eval (deadline k w.length)) ys).flatten) := by
  obtain ⟨ds,len,val,run⟩ := P.load i r fit
  have valid := r.counters.valid.replace ⟨3,by decide⟩ ds len
  have stored : Stores (layout (offset c 3 w) ds t) (offset c 3 w) ds :=
    stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have tr := ClaimInit.countdown i (by decide : 3 < 4) (by decide) valid len stored
  rw [RegisterLoop.cleared,RegisterLoop.overwrite _ _ _ _ (len.trans List.length_replicate.symm),
    show layout (offset c 3 w) (List.replicate (widthAt c w) false) t = t from
      r.counters.scratch,val] at tr
  exact branch (fun _ => RegisterLoop.untilTrue (repeatBody (InputLookup.step 1) ys))
    (quiet run) (repeat_run ys tr).2

theorem Done.append {T : Transducer s 1} {ys : Word} (h : Done T c k w t peak xs)
    (run : Call (0 : Position w) (offset c 4 w) R t t true ys) :
    Done (T.chain R.runOn) c k w t peak (xs ++ ys) := by
  obtain ⟨r,d,f,o,i,p,u,l⟩ := h
  obtain ⟨b,hb,eq,out,space⟩ := OutputLoop.chain_run run f i p u
  rw [o] at out
  exact ⟨r,b,hb,out,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,space.trans l⟩

theorem Done.zeros {T : Transducer s 1} (h : Done T c k w t peak xs) (P : Quadratic)
    (fit : P.eval (deadline k w.length) < 2^widthAt c w) :
    Done (T.chain (repeatCode k P [false]).runOn) c k w t peak
      (xs ++ List.replicate (P.eval (deadline k w.length)) false) := by
  have e (m : Nat) : (List.replicate m [false]).flatten = List.replicate m false := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ]; rfl
  simpa only [e] using h.append (copies h.1 P [false] fit 0)

end ATL.Complexity.QuadraticOutput
