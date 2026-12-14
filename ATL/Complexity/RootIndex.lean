import ATL.Complexity.DigitScan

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


abbrev phase := DigitScan.phase
abbrev zeros := DigitScan.zeros
def rule : DigitScan.Rule := fun _ _ => some false
abbrev cmd := DigitScan.cmd rule
abbrev scan := DigitScan.scan rule

abbrev Path (h : Nat) (q : Fin 5) (j : Nat) (t : Tape)
    (r : Fin 5) (l : Nat) (u : Tape) (a : Nat) :=
  DigitScan.Path rule h q j t r l u (List.replicate a false)

theorem result_eq (xs : Word) :
    DigitScan.result rule xs = List.replicate (significant (value xs)) false := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [DigitScan.result,ih,significant_cons,← List.replicate_append_replicate]
    split <;> rfl

theorem left (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+2) 1 (p+xs.length+1) (body (p+1) xs t)
      (phase (value xs)) p (body (p+1) (zeros xs) t) (significant (value xs)) := by
  unfold Path
  rw [← result_eq]
  exact DigitScan.left rule p xs t

theorem right (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+1) 3 p (body p xs t) 4 (p+xs.length+1) (body p xs t) 0 := by
  exact DigitScan.right rule p xs t

theorem sweep (p : Nat) (xs : Word) (t : Tape) :
    Path (p+xs.length+2) 0 (p+xs.length+2) (layout p xs t)
      4 (p+xs.length+2) (layout p (zeros xs) t) (significant (value xs)) := by
  unfold Path
  rw [← result_eq]
  exact DigitScan.sweep rule p xs t

variable {n : Nat} {M : Transducer n 1} {w : Word} {b h j l a : Nat}
  {q r : Fin 5} {t u : Tape} {i : Position w} {g : Fin 5 → Fin n}

theorem Path.run (path : Path h q j t r l u a) (sim : M.Simulates scan g)
    (entry : M.run w b = cell i (g q) j t) (bound : h < M.space w b) :
    ∃ d, M.run w d = cell i (g r) l u ∧
      M.output w d = M.output w b ++ List.replicate a false ∧ M.space w d = M.space w b := by
  exact DigitScan.Path.run path sim entry bound

theorem chain_scan {p : Nat} {xs : Word} (first : M.FirstHalt w b)
    (head : (M.run w b).head = p+xs.length+2)
    (loaded : (M.run w b).tape = layout p xs t) :
    let N := M.chain scan
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = (M.run w b).head ∧ (N.run w d).tape = layout p (zeros xs) t ∧
      N.output w d = M.output w b ++ List.replicate (significant (value xs)) false ∧
      N.space w d = M.space w b := by
  have res := DigitScan.chain_scan rule first head loaded
  rw [result_eq] at res
  exact res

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
  rw [zeros,DigitScan.zeros,len] at same
  have clear := same.trans ready.counters.scratch
  rw [o,out,size,← root_prefix] at word
  exact ⟨cap,v,d,hv,halt,word,cursor.trans (by rw [eq]; rfl),home.trans (by rw [eq]; rfl),
    clear.trans tape,clear.symm ▸ ready,peak.trans (budget.trans space),
    Nat.le_trans (Nat.le_of_eq (peak.trans budget)) bound⟩

end ATL.Complexity.RootIndex
