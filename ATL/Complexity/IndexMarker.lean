import ATL.Complexity.PaddedIndex

/-! Prepare the high bit for a successor field in the same bank as the root prefix. -/
namespace ATL.Complexity.IndexMarker
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream

variable {n a H k c : Nat} {w : Word} {t : Tape}

/-- A strict bound on twice the state count leaves a digit for the marker. -/
theorem marked_fit {b : Nat} (cap : ceiling n a H < 2^b)
    (v : StateId n a H) : PaddedIndex.marked v < 2^b := by
  have room : 2 * stateCount n a H < 2^b := by unfold ceiling at cap; omega
  cases b with
  | zero =>
    have := v.isLt
    simp only [Nat.pow_zero] at room
    omega
  | succ b =>
    rw [Nat.pow_succ] at room
    exact PaddedIndex.extra_digit v (by omega)

theorem marker_fit {b : Nat} (cap : ceiling n a H < 2^b) :
    2^indexWidth (stateCount n a H) < 2^b := by
  have fit := marked_fit cap ((states n a H).encode .root)
  exact Nat.lt_of_le_of_lt (PaddedIndex.marked_bounds _).1 fit

def bump := Control.branch (ClockRound.routine 1) (fun _ => call true 1)

def program (n a k : Nat) := Control.branch (RootIndex.prepare n a k) (fun _ => bump)

/-- Fill the significant digits with ones and increment without overflow. -/
theorem bump_run (i : Position w) (valid : Valid c 5 w t) (xs : Word)
    (len : xs.length = widthAt c w) (pos : 0 < value xs)
    (room : 2^RootIndex.significant (value xs) < 2^widthAt c w) :
    ∃ ys, ys.length = widthAt c w ∧ value ys = 2^RootIndex.significant (value xs) ∧
      StateCount.Run c i bump (layout (offset c 3 w) xs t)
        (layout (offset c 3 w) ys t) false := by
  have v := valid.replace ⟨3,by decide⟩ xs len
  have stored : Stores (layout (offset c 3 w) xs t) (offset c 3 w) xs :=
    stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have fill := ClockRound.remote i 0 v (by decide : 3+(0+1) < 5) len stored
  have sz := (ClockRound.length_fill xs).trans len
  have value_fill : value (ClockRound.fill xs) + 1 = 2^RootIndex.significant (value xs) := by
    rw [ClockRound.fill_positive xs pos,RootIndex.significant,if_neg (Nat.ne_of_gt pos),
      Circular.horizon]
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  have ok : flag true (ClockRound.fill xs) = false := by
    cases e : flag true (ClockRound.fill xs) with
    | false => rfl
    | true =>
      have bad := (overflow_iff _).mp e
      rw [sz,value_fill] at bad
      omega
  have filled := valid.replace ⟨3,by decide⟩ (ClockRound.fill xs) sz
  have hold : Stores (layout (offset c 3 w) (ClockRound.fill xs) t)
      (offset c 3 w) (ClockRound.fill xs) := stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have inc := slot_call (i := i) true filled (by decide : 3 < 4) (by decide) sz hold
    (show offset c 0 w ≤ offset c 3 w by unfold offset; omega)
  rw [ok,updated,RegisterLoop.overwrite _ _ _ _ (width true _).symm] at inc
  have round : Exec i (offset c 3 w) (offset c 4 w) (ClockRound.routine 1)
      (layout (offset c 3 w) xs t) (layout (offset c 3 w) (ClockRound.fill xs) t)
      (ClockRound.seen xs) := by
    rw [← RegisterLoop.overwrite (offset c 3 w) xs (ClockRound.fill xs) t
      (ClockRound.length_fill xs).symm]
    exact fill
  exact ⟨_,(width true _).trans sz,(succ_of_no_overflow _ ok).trans value_fill,
    Exec.branching (fun _ => call true 1)
      (Silent.widen round (by unfold offset; omega) (Nat.le_refl _)) inc⟩

theorem load (i : Position w) (ready : ClaimInit.Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let Q := stateCount n a (deadline k w.length)
    ∃ ys, ys.length = widthAt c w ∧ value ys = 2^indexWidth Q ∧
      StateCount.Run c i (program n a k) t (layout (offset c 3 w) ys t) false := by
  intro Q
  obtain ⟨xs,len,size,run⟩ := RootIndex.predecessor ready cap i
  have pos : 0 < value xs := by
    have := indexWidth_pos Q
    by_cases zero : value xs = 0
    · rw [zero,RootIndex.significant,if_pos rfl] at size
      exact False.elim ((Nat.ne_of_gt this) size.symm)
    · omega
  obtain ⟨ys,sz,val,step⟩ := bump_run i ready.counters.valid xs len pos
    (by rw [size]; exact marker_fit cap)
  exact ⟨ys,sz,val.trans (congrArg (fun d => 2^d) size),Exec.branching (fun _ => bump) run step⟩

/-- Link the silent computation to any initialized prefix. -/
theorem chain_load {r b : Nat} {M : Transducer r 1}
    (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w (M.run w b).tape 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let N := M.chain (program n a k).runOn
    let Q := stateCount n a (deadline k w.length)
    ∃ d ys, N.FirstHalt w d ∧ ys.length = widthAt c w ∧ value ys = 2^indexWidth Q ∧
      (N.run w d).input = (M.run w b).input ∧ (N.run w d).head = offset c 4 w ∧
      (N.run w d).tape = layout (offset c 3 w) ys (M.run w b).tape ∧
      N.output w d = M.output w b ∧ N.space w d = M.space w b := by
  obtain ⟨ys,len,val,run⟩ := load (M.run w b).input ready cap
  obtain ⟨d,h,eq,out,space⟩ := Exec.chain_run run first rfl head rfl
  refine ⟨d,ys,h,len,val,?_,?_,?_,out,space⟩
  all_goals rw [eq]; rfl

def machine (n a c k : Nat) :=
  (RootRow.machine n a c k).chain (program n a k).runOn

/-- The blank-tape prefix, high bit and every marked target share one bank.
Only the high bit has been prepared at this halt. -/
theorem before_target (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let N := machine n a c k
      let H := deadline k w.length
      let Q := stateCount n a H
      let L := RootRow.start Q + (rootCount n a H + 4)
      ceiling n a H < 2^widthAt c w ∧
      (∀ x : Fin Q, PaddedIndex.marked x < 2^widthAt c w) ∧
      ∃ v d ys, I.FirstHalt w v ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take L ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
        ClaimInit.Ready c k w (I.run w v).tape 0 0 ∧
        ys.length = widthAt c w ∧ value ys = 2^indexWidth Q ∧
        (N.run w d).tape = layout (offset c 3 w) ys (I.run w v).tape ∧
        N.space w d = I.space w v ∧
        N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := RootRow.before_successors D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,b,hv,hb,out,pos,head,tape,ready,space,bound⟩ := all w
  obtain ⟨d,ys,halt,len,val,cursor,home,loaded,o,peak⟩ := chain_load hb head ready cap
  rw [tape] at loaded ready
  exact ⟨cap,marked_fit cap,v,d,ys,hv,halt,o.trans out,cursor.trans pos,home,ready,
    len,val,loaded,peak.trans space,Nat.le_trans (Nat.le_of_eq peak) bound⟩

end ATL.Complexity.IndexMarker
