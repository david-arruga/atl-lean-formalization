import ATL.Complexity.StateCount

/-! Scan a little-endian register from its high end, clearing it on the way.
A fixed output rule handles the first significant digit and the following digits. -/
namespace ATL.Complexity.DigitScan
open Transducer Adjacent BinaryCounter RegisterMove Encoding

abbrev Rule := Bool → Bool → Option Bool
variable (emit : Rule)

def phase (v : Nat) : Fin 5 := if v = 0 then 1 else 2

/-- Leave home, skip padding, emit digits, return to home, halt. -/
def cmd (q : Fin 5) (s : Symbol 1) : Command 5 1 :=
  if q = 0 then ⟨1,.stay,s,.left,none⟩
  else if q = 3 then
    match s with
    | .blank => ⟨4,.stay,s,.right,none⟩
    | _ => ⟨3,.stay,s,.right,none⟩
  else match s with
    | .blank => ⟨1,.stay,s,.left,none⟩
    | .work _ => ⟨3,.stay,s,.right,none⟩
    | .input b =>
      if q = 2 ∨ b then ⟨2,.stay,.input false,.left,emit (decide (q = 2)) b⟩
      else ⟨1,.stay,s,.left,none⟩

def scan : Transducer 5 1 where
  start := 0
  halt q := q == 4
  transition q _ s := cmd emit q s

/-- A bounded segment with its exact output. -/
inductive Path (emit : Rule) (home : Nat) : Fin 5 → Nat → Tape → Fin 5 → Nat → Tape → Word → Prop where
  | step {q r : Fin 5} {j l : Nat} {t u : Tape} {s a : Symbol 1} {m : Motion}
      {o : Option Bool} (live : q ≠ 4) (read : t j = s)
      (act : cmd emit q s = ⟨r,.stay,a,m,o⟩) (pos : move j m = l)
      (write : put t j a = u) (bound : l ≤ home) :
      Path emit home q j t r l u o.toList
  | join {q r f j l h t u v a b} :
      Path emit home q j t r l u a → Path emit home r l u f h v b → Path emit home q j t f h v (a++b)

def zeros (xs : Word) := List.replicate xs.length false

def result : Word → Word
  | [] => []
  | b::xs => result xs ++
      (if value (b::xs) = 0 then [] else (emit (decide (phase (value xs) = 2)) b).toList)

theorem left (p : Nat) (xs : Word) (t : Tape) :
    Path emit (p+xs.length+2) 1 (p+xs.length+1) (body (p+1) xs t)
      (phase (value xs)) p (body (p+1) (zeros xs) t) (result emit xs) := by
  induction xs generalizing p t with
  | nil =>
    have e : body (p+1) [] t (p+1) = .blank := by simp [body,put]
    exact .step (by decide) e (m := .left) (o := none) rfl rfl (same _ _ _ e) (by simp)
  | cons b xs ih =>
    rw [body,show zeros (b::xs) = false :: zeros xs by simp [zeros,List.replicate_succ],
      body,result,List.length_cons]
    have recu := ih (p+1) (put t (p+1) (.input b))
    have E : p+(xs.length+1) = p+1+xs.length := by omega
    rw [E]
    refine .join recu ?_
    have e : body (p+1+1) (zeros xs) (put t (p+1) (.input b)) (p+1) = .input b := by
      rw [outside _ _ _ _ (.inl (by omega))]
      simp [put]
    have wr := BinaryCounter.overwrite (p+1+1) (zeros xs) t (p+1) (.input b) (.input false) (by omega)
    by_cases h : value (b::xs) = 0
    · have z : value xs = 0 := by rw [value] at h; omega
      have f : b = false := by cases b <;> simp [value] at * <;> omega
      rw [if_pos h,phase,if_pos z,phase,if_pos h]
      subst b
      exact .step (by decide) e (m := .left) (o := none) rfl rfl wr (by omega)
    · simp only [if_neg h,phase]
      let q : Fin 5 := if value xs = 0 then 1 else 2
      have act : cmd emit q (.input b) =
          ⟨2,.stay,.input false,.left,emit (decide (q = 2)) b⟩ := by
        unfold q
        split
        · rename_i z
          cases b <;> simp [value,z] at h <;> rfl
        · cases b <;> rfl
      exact .step (by split <;> decide) e act rfl wr (by omega)

theorem right (p : Nat) (xs : Word) (t : Tape) :
    Path emit (p+xs.length+1) 3 p (body p xs t) 4 (p+xs.length+1) (body p xs t) [] := by
  induction xs generalizing p t with
  | nil =>
    have e : body p [] t p = .blank := by simp [body,put]
    exact .step (by decide) e (m := .right) (o := none) rfl rfl (same _ _ _ e)
      (Nat.le_refl _)
  | cons b xs ih =>
    rw [body,List.length_cons,show p+(xs.length+1) = p+1+xs.length by omega]
    have e : body (p+1) xs (put t p (.input b)) p = .input b := by
      rw [outside _ _ _ _ (.inl (by omega))]
      simp [put]
    exact .join (.step (by decide) e (m := .right) (o := none) rfl rfl
      (same _ _ _ e) (by simp [move]; omega)) (ih _ _)

theorem sweep (p : Nat) (xs : Word) (t : Tape) :
    Path emit (p+xs.length+2) 0 (p+xs.length+2) (layout p xs t)
      4 (p+xs.length+2) (layout p (zeros xs) t) (result emit xs) := by
  let h := p+xs.length+2
  have start : Path emit h 0 h (layout p xs t) 1 (p+xs.length+1) (layout p xs t) [] :=
    .step (by decide) rfl (m := .left) (o := none) rfl rfl (same _ _ _ rfl)
      (by unfold h; omega)
  have e := marker p (zeros xs) t
  have turn : Path emit h (phase (value xs)) p (layout p (zeros xs) t)
      3 (p+1) (layout p (zeros xs) t) [] := by
    unfold phase
    split <;> exact .step (by decide) e (m := .right) (o := none) rfl rfl
      (same _ _ _ e) (by unfold h; omega)
  have back := right emit (p+1) (zeros xs) (put t p (.work 0))
  rw [show p+1+(zeros xs).length+1 = h by simp [zeros,h]; omega] at back
  simpa only [List.nil_append,List.append_nil,h,layout] using
    start.join ((left emit p xs (put t p (.work 0))).join (turn.join back))

variable {n : Nat} {M : Transducer n 1} {w : Word} {b h j l : Nat} {a : Word}
  {q r : Fin 5} {t u : Tape} {i : Position w} {g : Fin 5 → Fin n}

theorem Path.run {emit : Rule} (path : Path emit h q j t r l u a) (sim : M.Simulates (scan emit) g)
    (entry : M.run w b = cell i (g q) j t) (bound : h < M.space w b) :
    ∃ d, M.run w d = cell i (g r) l u ∧
      M.output w d = M.output w b ++ a ∧ M.space w d = M.space w b := by
  induction path generalizing b with
  | @step q r j l t u s x m o live read act pos write le =>
    have tick : (scan emit).tick (cell i q j t) = (cell i r l u,o) := by
      simp only [Transducer.tick,scan,cell,beq_iff_eq,live,if_false,read,act,shift,pos]
      rw [← write]
      rfl
    have step := sim (cell i q j t) (by simp [scan,cell,live])
    rw [tick] at step
    have next : M.run w (b+1) = cell i (g r) l u := by
      rw [Transducer.run,entry]
      exact congrArg Prod.fst step
    refine ⟨b+1,next,?_,?_⟩
    · have eq : M.tick (cell i (g q) j t) = (cell i (g r) l u,o) := step
      rw [output,entry,eq]
    · rw [space,next]
      exact Nat.max_eq_left (show l+1 ≤ M.space w b by omega)
  | join _ _ ih ih' =>
    obtain ⟨v,state,out,peak⟩ := ih entry bound
    obtain ⟨d,last,o,s⟩ := ih' state (by omega)
    exact ⟨d,last,by rw [o,out,List.append_assoc],s.trans peak⟩

theorem chain_scan {p : Nat} {xs : Word} (first : M.FirstHalt w b)
    (head : (M.run w b).head = p+xs.length+2)
    (loaded : (M.run w b).tape = layout p xs t) :
    let N := M.chain (scan emit)
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = (M.run w b).head ∧ (N.run w d).tape = layout p (zeros xs) t ∧
      N.output w d = M.output w b ++ result emit xs ∧
      N.space w d = M.space w b := by
  let N := M.chain (scan emit)
  obtain ⟨eq,o,space⟩ := Simulates.prefix (chain_left M (scan emit)) rfl first b (Nat.le_refl _)
  have entry : N.run w b = cell (M.run w b).input (rightLabel n (scan emit).start)
      (p+xs.length+2) (layout p xs t) := by
    have stop := first.1
    unfold Halted at stop
    simp only [N,eq,relabel,leftLabel,stop,if_true,cell,head,loaded]
  have bound := M.head_lt w b
  rw [head,← space] at bound
  obtain ⟨d,done,out,peak⟩ := (sweep emit p xs t).run (chain_right M (scan emit)) entry bound
  have halt : N.Halted w d := by
    unfold Halted N
    rw [done]
    simp [chain,cell,rightLabel,scan]
  obtain ⟨v,le,hv⟩ := LengthNavigation.earliest d halt
  obtain ⟨fr,fo⟩ := N.frozen hv.1 le
  have after : b < v := by
    apply Nat.lt_of_not_ge
    intro early
    have stuck := (N.frozen hv.1 early).1
    have bad : N.Halted w b := by unfold Halted; rw [stuck]; exact hv.1
    unfold Halted at bad
    rw [entry] at bad
    simp [N,chain,cell,rightLabel,scan] at bad
  have same : N.space w v = M.space w b := by
    have low := N.space_mono (w := w) (Nat.le_of_lt after)
    have high := N.space_mono (w := w) le
    unfold N at *
    omega
  rw [o] at out
  have endState : N.run w v = _ := fr.symm.trans done
  refine ⟨v,hv,?_,?_,?_,fo.symm.trans out,same⟩
  all_goals rw [endState]; first | rfl | exact head.symm

end ATL.Complexity.DigitScan
