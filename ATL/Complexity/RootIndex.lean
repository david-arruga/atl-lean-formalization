import ATL.Complexity.StateCount

/-! Emit the binary root field by scanning the predecessor of the state count. -/
namespace ATL.Complexity.RootIndex
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream

def significant (v : Nat) := if v = 0 then 0 else v.log2 + 1

theorem significant_cons (b : Bool) (xs : Word) :
    significant (value (b::xs)) = significant (value xs) +
      (if value (b::xs) = 0 then 0 else 1) := by
  by_cases h : value xs = 0
  · cases b <;> simp [significant,value,h,Nat.log2_def]
  have e : value (b::xs) = b.toNat + 2 * value xs := rfl
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have div : value (b::xs) / 2 = value xs := by omega
  simp only [significant,if_neg h,if_neg (show value (b::xs) ≠ 0 by omega)]
  rw [Nat.log2_def (value (b::xs)),if_pos (by omega),div]

def phase (v : Nat) : Fin 5 := if v = 0 then 1 else 2

/-- Leave home, skip padding, emit zeros, return to home, halt. -/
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
      if q = 2 ∨ b then ⟨2,.stay,.input false,.left,some false⟩
      else ⟨1,.stay,s,.left,none⟩

def scan : Transducer 5 1 where
  start := 0
  halt q := q == 4
  transition q _ s := cmd q s

/-- A bounded segment emitting only zeros. -/
inductive Path (home : Nat) : Fin 5 → Nat → Tape → Fin 5 → Nat → Tape → Nat → Prop where
  | step {q r : Fin 5} {j l : Nat} {t u : Tape} {s a : Symbol 1} {m : Motion}
      {o : Option Bool} (live : q ≠ 4) (read : t j = s)
      (act : cmd q s = ⟨r,.stay,a,m,o⟩) (pos : move j m = l)
      (write : put t j a = u) (bound : l ≤ home) (bit : o ≠ some true) :
      Path home q j t r l u o.toList.length
  | join {q r f j l h t u v a b} :
      Path home q j t r l u a → Path home r l u f h v b → Path home q j t f h v (a+b)

def zeros (xs : Word) := List.replicate xs.length false

theorem left (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+2) 1 (p+xs.length+1) (body (p+1) xs t)
      (phase (value xs)) p (body (p+1) (zeros xs) t) (significant (value xs)) := by
  induction xs generalizing p t with
  | nil =>
    have e : body (p+1) [] t (p+1) = .blank := by simp [body,put]
    exact .step (by decide) e (m := .left) (o := none) rfl rfl (same _ _ _ e) (by simp) (by decide)
  | cons b xs ih =>
    rw [body,show zeros (b::xs) = false :: zeros xs by simp [zeros,List.replicate_succ],
      body,significant_cons,List.length_cons]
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
      exact .step (by decide) e (m := .left) (o := none) rfl rfl wr (by omega) (by decide)
    · rw [if_neg h,phase,phase,if_neg h]
      have act : cmd (if value xs = 0 then 1 else 2) (.input b) =
          ⟨2,.stay,.input false,.left,some false⟩ := by
        split
        · rename_i z
          cases b <;> simp [value,z] at h <;> rfl
        · cases b <;> rfl
      exact .step (by split <;> decide) e act rfl wr (by omega) (by decide)

theorem right (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+1) 3 p (body p xs t) 4 (p+xs.length+1) (body p xs t) 0 := by
  induction xs generalizing p t with
  | nil =>
    have e : body p [] t p = .blank := by simp [body,put]
    exact .step (by decide) e (m := .right) (o := none) rfl rfl (same _ _ _ e)
      (Nat.le_refl _) (by decide)
  | cons b xs ih =>
    rw [body,List.length_cons,show p+(xs.length+1) = p+1+xs.length by omega]
    have e : body (p+1) xs (put t p (.input b)) p = .input b := by
      rw [outside _ _ _ _ (.inl (by omega))]
      simp [put]
    exact .join (.step (by decide) e (m := .right) (o := none) rfl rfl
      (same _ _ _ e) (by omega) (by decide)) (ih _ _)

theorem sweep (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+2) 0 (p+xs.length+2) (layout p xs t)
      4 (p+xs.length+2) (layout p (zeros xs) t) (significant (value xs)) := by
  let h := p+xs.length+2
  have start : Path h 0 h (layout p xs t) 1 (p+xs.length+1) (layout p xs t) 0 :=
    .step (by decide) rfl (m := .left) (o := none) rfl rfl (same _ _ _ rfl)
      (by unfold h; omega) (by decide)
  have e := marker p (zeros xs) t
  have turn : Path h (phase (value xs)) p (layout p (zeros xs) t)
      3 (p+1) (layout p (zeros xs) t) 0 := by
    unfold phase
    split <;> exact .step (by decide) e (m := .right) (o := none) rfl rfl
      (same _ _ _ e) (by unfold h; omega) (by decide)
  have back := right (p+1) (zeros xs) (put t p (.work 0))
  rw [show p+1+(zeros xs).length+1 = h by simp [zeros,h]; omega] at back
  simpa only [Nat.zero_add,Nat.add_zero,h,layout] using
    start.join ((left p xs (put t p (.work 0))).join (turn.join back))

variable {n : Nat} {M : Transducer n 1} {w : Word} {b h j l a : Nat}
  {q r : Fin 5} {t u : Tape} {i : Position w} {g : Fin 5 → Fin n}

theorem Path.run (path : Path h q j t r l u a) (sim : M.Simulates scan g)
    (entry : M.run w b = cell i (g q) j t) (bound : h < M.space w b) :
    ∃ d, M.run w d = cell i (g r) l u ∧
      M.output w d = M.output w b ++ List.replicate a false ∧ M.space w d = M.space w b := by
  induction path generalizing b with
  | @step q r j l t u s x m o live read act pos write le bit =>
    have tick : scan.tick (cell i q j t) = (cell i r l u,o) := by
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
      cases o with
      | none => rfl
      | some v => cases v <;> first | rfl | contradiction
    · rw [space,next]
      exact Nat.max_eq_left (show l+1 ≤ M.space w b by omega)
  | join _ _ ih ih' =>
    obtain ⟨v,state,out,peak⟩ := ih entry bound
    obtain ⟨d,last,o,s⟩ := ih' state (by omega)
    exact ⟨d,last,by rw [o,out,List.append_assoc,List.replicate_append_replicate],s.trans peak⟩

theorem chain_scan {p : Nat} {xs : Word} (first : M.FirstHalt w b)
    (head : (M.run w b).head = p+xs.length+2)
    (loaded : (M.run w b).tape = layout p xs t) :
    let N := M.chain scan
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = (M.run w b).head ∧ (N.run w d).tape = layout p (zeros xs) t ∧
      N.output w d = M.output w b ++ List.replicate (significant (value xs)) false ∧
      N.space w d = M.space w b := by
  let N := M.chain scan
  obtain ⟨eq,o,space⟩ := Simulates.prefix (chain_left M scan) rfl first b (Nat.le_refl _)
  have entry : N.run w b = cell (M.run w b).input (rightLabel n scan.start)
      (p+xs.length+2) (layout p xs t) := by
    have stop := first.1
    unfold Halted at stop
    simp only [N,eq,relabel,leftLabel,stop,if_true,cell,head,loaded]
  have bound := M.head_lt w b
  rw [head,← space] at bound
  obtain ⟨d,done,out,peak⟩ := (sweep p xs t).run (chain_right M scan) entry bound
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

theorem zero_bits (d : Nat) (z : Word) :
    emitBits (fun l b => l ++ [b]) d 0 z = z ++ List.replicate d false := by
  induction d generalizing z with
  | zero => simp [emitBits]
  | succ d ih =>
    rw [emitBits,if_pos (Nat.pow_pos (by decide)),ih,List.append_assoc,List.replicate_succ]
    rfl

theorem zero_index {Q : Nat} (j : Fin Q) (zero : j.val = 0) :
    putIndex j [] = List.replicate (indexWidth Q) false := by
  have e := emitIndex_eq (fun (l : Word) b => l ++ [b]) j []
  rw [zero,zero_bits,List.nil_append] at e
  have fold (l z : Word) : l.foldl (fun u b => u ++ [b]) z = z ++ l := by
    induction l generalizing z with
    | nil => simp
    | cons b l ih => simp [ih]
  rw [fold,List.nil_append] at e
  exact e.symm

theorem root_prefix {n a : Nat} (D : Machine n a) (k : Nat) (w : Word) :
    let Q := stateCount n a (deadline k w.length)
    let L := 5+(Q+1)
    (streamedWord D k w).take (L+indexWidth Q) =
      (streamedWord D k w).take L ++ List.replicate (indexWidth Q) false := by
  intro Q L
  rw [UnaryOutput.state_prefix,FixedOutput.split_stream,FixedOutput.middle]
  have field : Block.positive.bits (instanceAt D k w).states = putHeader Q [] := rfl
  have root : (Block.index (instanceAt D k w).states.val).bits (instanceAt D k w).start =
      List.replicate (indexWidth Q) false :=
    zero_index (instanceAt D k w).start rfl
  rw [field,root,← List.append_assoc,← List.append_assoc,
    List.append_assoc (FixedOutput.headers ++ putHeader Q [] ++ List.replicate (indexWidth Q) false)]
  have len : (FixedOutput.headers ++ putHeader Q [] ++
      List.replicate (indexWidth Q) false).length = L+indexWidth Q := by
    rw [List.length_append,List.length_append,putHeader_length,List.length_replicate]
    rfl
  rw [← len,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

def prepare (n a k : Nat) := Control.branch (StateCount.program n a k) (fun _ => Decrement.dec 1)

/-- The scratch slot receives Q minus one. The other cells are unchanged. -/
theorem predecessor {c k n a : Nat} (ready : ClaimInit.Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) (cursor : Position w) :
    let Q := stateCount n a (deadline k w.length)
    ∃ ys, ys.length = widthAt c w ∧ significant (value ys) = indexWidth Q ∧
      StateCount.Run c cursor (prepare n a k) t (layout (offset c 3 w) ys t) false := by
  intro Q
  obtain ⟨ds,len,val,run⟩ := StateCount.load cursor ready cap
  have pos : 1 < Q := by unfold Q stateCount; omega
  have valid := ready.counters.valid.replace ⟨3,by decide⟩ ds len
  have stored : Stores (layout (offset c 3 w) ds t) (offset c 3 w) ds :=
    stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have dec := Decrement.remote_exec cursor 0 valid (by decide : 3+(0+1) < 5) len stored
  obtain ⟨ok,e⟩ := Decrement.positive ds (Nat.lt_trans (by decide : 0 < 1) (val.symm ▸ pos))
  rw [ok,Decrement.changeAt,RegisterLoop.overwrite _ _ _ _ (Decrement.length_pred ds).symm] at dec
  refine ⟨_,(Decrement.length_pred ds).trans len,?_,
    Exec.branching (fun _ => Decrement.dec 1) run
      (Silent.widen dec (by unfold offset; omega) (Nat.le_refl _))⟩
  rw [e,val,significant,if_neg (show Q-1 ≠ 0 by omega)]
  rfl

def machine (n a c k : Nat) :=
  ((StateCount.machine n a c k).chain (prepare n a k).runOn).chain scan

theorem before_rows {n a : Nat} (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let N := machine n a c k
      let Q := stateCount n a (deadline k w.length)
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      ∃ v d, I.FirstHalt w v ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (5+(Q+1)+indexWidth Q) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
        (N.run w d).tape = (I.run w v).tape ∧
        ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
        N.space w d = I.space w v ∧
        N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := StateCount.first_three D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,b,hv,_,hb,out,pos,head,tape,ready,space,bound⟩ := all w
  obtain ⟨ys,len,size,run⟩ := predecessor ready cap 0
  obtain ⟨s,first,eq,o,budget⟩ := Exec.chain_run run hb pos head rfl
  obtain ⟨d,halt,cursor,home,same,word,peak⟩ :=
    chain_scan (xs := ys) (p := offset c 3 w) (t := ((StateCount.machine n a c k).run w b).tape)
      first (by rw [eq,len]; exact stride c 3 w) (by rw [eq]; rfl)
  rw [zeros,len] at same
  have clear := same.trans ready.counters.scratch
  rw [o,out,size,← root_prefix] at word
  exact ⟨cap,v,d,hv,halt,word,cursor.trans (by rw [eq]; rfl),home.trans (by rw [eq]; rfl),
    clear.trans tape,clear.symm ▸ ready,peak.trans (budget.trans space),
    Nat.le_trans (Nat.le_of_eq (peak.trans budget)) bound⟩

end ATL.Complexity.RootIndex
