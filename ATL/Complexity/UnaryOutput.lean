import ATL.Complexity.FixedOutput

/-! Emit a unary header by consuming a full-width binary register. -/
namespace ATL.Complexity.UnaryOutput
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop Encoding

variable (R : Routine)

/-- Each local return adds one output tick. False restarts the body
after emitting one. True emits the delimiter and halts. -/
def control : Transducer (R.n+1) 1 where
  start := R.runOn.start.castSucc
  halt q := decide (q.val = R.n)
  transition q a s :=
    if h : q.val < R.n then
      let p : Fin R.n := ⟨q.val,h⟩
      if R.runOn.halt p then
        ⟨if R.readFlag p then Fin.last R.n else R.runOn.start.castSucc,
          .stay,s,.stay,some (!R.readFlag p)⟩
      else retarget Fin.castSucc (R.runOn.transition p a s)
    else ⟨q,.stay,s,.stay,none⟩

theorem simulation : (control R).Simulates R.runOn Fin.castSucc := by
  intro w z live
  have ne := Nat.ne_of_lt z.control.isLt
  simp only [tick,relabel,control,Fin.val_castSucc,ne,decide_false,Bool.false_eq_true,
    if_false,dif_pos z.control.isLt,live,retarget]

variable {w : Word} {i : Position w} {lo home : Nat} {t u : Tape}

def resume (f : Bool) : Fin (R.n+1) := if f then Fin.last R.n else (control R).start

theorem emit_tick (i : Position w) (home : Nat) (t : Tape) (f : Bool) :
    (control R).tick (cell i (R.exit f).castSucc home t) =
      (cell i (resume R f) home t,some (!f)) := by
  have keep : (fun j => if j = home then t home else t j) = t := by
    funext j
    by_cases h : j = home <;> simp [h]
  have lt := (R.exit f).isLt
  simp [tick,cell,resume,control,Nat.ne_of_lt lt,lt,R.final,R.decode,shift,move,keep]

variable {R} {n b : Nat} {M : Transducer n 1} {g : Fin (R.n+1) → Fin n}

theorem body_sim (sim : M.Simulates (control R) g) :
    M.Simulates R.runOn (fun q => g q.castSucc) := by
  intro v z live
  have alive : (control R).halt z.control.castSucc = false := by
    simp [control,Nat.ne_of_lt z.control.isLt]
  have eq := sim (relabel Fin.castSucc z) alive
  rw [simulation R z live] at eq
  exact eq

theorem body_run {f : Bool} (sim : M.Simulates (control R) g)
    (entry : M.run w b = cell i (g (control R).start) home t)
    (run : Exec i lo home R t u f) :
    ∃ d > b, M.run w d = cell i (g (resume R f)) home u ∧
      M.output w d = M.output w b ++ [!f] ∧ M.space w d = M.space w b := by
  obtain ⟨v,lt,eq,out,space⟩ := run.run (body_sim sim) entry
  have live : (control R).halt (R.exit f).castSucc = false := by
    simp [control,Nat.ne_of_lt (R.exit f).isLt]
  have step := sim (cell i (R.exit f).castSucc home u) live
  rw [emit_tick] at step
  change M.run w v = relabel g (cell i (R.exit f).castSucc home u) at eq
  have next : M.run w (v+1) = cell i (g (resume R f)) home u := by
    rw [Transducer.run,eq,step]
    rfl
  refine ⟨v+1,by omega,next,?_,?_⟩
  · rw [output,eq,step,out]
    rfl
  · have bound := M.head_lt w b
    rw [entry] at bound
    rw [Transducer.space,space,next]
    exact Nat.max_eq_left bound

/-- A trace counts body calls, including the final true return. -/
theorem trace_output {m : Nat} (sim : M.Simulates (control R) g)
    (entry : M.run w b = cell i (g (control R).start) home t)
    (trace : Trace i lo home R t m u) :
    0 < m ∧ ∃ d > b, M.run w d = cell i (g (Fin.last R.n)) home u ∧
      M.output w d = M.output w b ++ putHeader (m-1) [] ∧ M.space w d = M.space w b := by
  induction trace generalizing b with
  | last call => exact ⟨by decide,body_run sim entry call⟩
  | @more t v u m call tail ih =>
    obtain ⟨s,lt,eq,out,space⟩ := body_run sim entry call
    obtain ⟨pos,d,gt,done,o,peak⟩ := ih (b := s) eq
    refine ⟨Nat.succ_pos _,d,Nat.lt_trans lt gt,done,?_,peak.trans space⟩
    rw [o,out,List.append_assoc]
    cases m with
    | zero => contradiction
    | succ m => rfl

theorem chain_trace {m : Nat} (first : M.FirstHalt w b)
    (trace : Trace (M.run w b).input lo (M.run w b).head R (M.run w b).tape m u) :
    let N := M.chain (control R)
    ∃ d > b, N.FirstHalt w d ∧
      N.run w d = cell (M.run w b).input (rightLabel n (Fin.last R.n)) (M.run w b).head u ∧
      N.output w d = M.output w b ++ putHeader (m-1) [] ∧ N.space w d = M.space w b := by
  let N := M.chain (control R)
  obtain ⟨eq,o,space⟩ := Simulates.prefix (chain_left M (control R)) rfl first b (Nat.le_refl _)
  have entry : N.run w b = cell (M.run w b).input (rightLabel n (control R).start)
      (M.run w b).head (M.run w b).tape := by
    have stop := first.1
    unfold Halted at stop
    simp only [N,eq,relabel,leftLabel,stop,if_true,cell]
  obtain ⟨_,d,_,done,out,peak⟩ := trace_output (chain_right M (control R)) entry trace
  have halt : N.Halted w d := by
    unfold Halted N
    rw [done]
    simp [chain,cell,rightLabel,control]
  obtain ⟨v,le,hv⟩ := LengthNavigation.earliest d halt
  obtain ⟨fr,fo⟩ := N.frozen hv.1 le
  have after : b < v := by
    apply Nat.lt_of_not_ge
    intro early
    have stuck := (N.frozen hv.1 early).1
    have bad : N.Halted w b := by unfold Halted; rw [stuck]; exact hv.1
    unfold Halted at bad
    rw [entry] at bad
    simp [N,chain,cell,rightLabel,control,Nat.ne_of_lt R.runOn.start.isLt] at bad
  have same : N.space w v = M.space w b := by
    have low := N.space_mono (w := w) (Nat.le_of_lt after)
    have high := N.space_mono (w := w) le
    unfold N at *
    omega
  rw [o] at out
  exact ⟨v,after,hv,fr.symm.trans done,fo.symm.trans out,same⟩

/-- Only the distance from the home marker is compiled into control.
The number of ones is determined by the digits on the work tape. -/
def machine (distance : Nat) := control (InputLookup.step distance)

variable {c r j h : Nat} {xs : List Bool}

theorem header_run (first : M.FirstHalt w b)
    (head : (M.run w b).head = offset c h w)
    (left : j < h) (bound : h < r)
    (valid : Valid c r w (M.run w b).tape)
    (len : xs.length = widthAt c w) (stored : Stores (M.run w b).tape (offset c j w) xs) :
    let N := M.chain (machine (h-j))
    ∃ d > b, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c h w ∧
      (N.run w d).tape = cleared c j w (M.run w b).tape ∧
      N.output w d = M.output w b ++ putHeader (value xs) [] ∧
      N.space w d = M.space w b := by
  have trace := ClaimInit.countdown (M.run w b).input left bound valid len stored
  rw [← head] at trace
  obtain ⟨d,lt,halt,eq,out,space⟩ := chain_trace first trace
  refine ⟨d,lt,halt,?_,?_,?_,out,space⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · exact head
  · rfl

theorem clear_frame (stored : Stores t (offset c j w) xs)
    (len : xs.length = widthAt c w) :
    Transfer.Unchanged c j j w t (cleared c j w t) := by
  intro x away _
  exact Transfer.outside_write stored (List.length_replicate.trans len.symm) (by rwa [len])

open ClaimGame ClaimGame.Stream

theorem state_prefix {p a : Nat} (D : Machine p a) (k : Nat) (w : Word) :
    let Q := stateCount p a (deadline k w.length)
    (streamedWord D k w).take (5 + (Q+1)) = FixedOutput.headers ++ putHeader Q [] := by
  intro Q
  rw [FixedOutput.split_stream,FixedOutput.middle]
  have field : Block.positive.bits (instanceAt D k w).states = putHeader Q [] := rfl
  rw [field,← List.append_assoc, List.append_assoc (FixedOutput.headers ++ _)]
  have len : (FixedOutput.headers ++ putHeader Q []).length = 5+(Q+1) := by
    rw [List.length_append,putHeader_length]
    rfl
  rw [← len,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

/-- A preceding stage must supply the state count in slot 3, with
the rest of the initialized tape unchanged. Emission consumes the
count and recovers that original tape exactly. -/
theorem state_header {p a k : Nat} (D : Machine p a)
    (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w t 0 0)
    (written : M.output w b = FixedOutput.headers)
    (len : xs.length = widthAt c w)
    (count : value xs = stateCount p a (deadline k w.length))
    (loaded : (M.run w b).tape = layout (offset c 3 w) xs t) :
    let N := M.chain (machine 1)
    let Q := stateCount p a (deadline k w.length)
    ∃ d > b, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c 4 w ∧ (N.run w d).tape = t ∧
      ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
      N.output w d = (streamedWord D k w).take (5+(Q+1)) ∧ N.space w d = M.space w b := by
  have valid : Valid c 5 w (M.run w b).tape := by
    rw [loaded]
    exact ready.counters.valid.replace ⟨3,by decide⟩ xs len
  have stored : Stores (M.run w b).tape (offset c 3 w) xs := by
    rw [loaded]
    exact stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  obtain ⟨d,lt,halt,pos,home,tape,out,space⟩ :=
    header_run first head (by decide : 3 < 4) (by decide) valid len stored
  have eq : cleared c 3 w (M.run w b).tape = t := by
    rw [loaded,cleared,overwrite _ _ _ _ (len.trans List.length_replicate.symm)]
    exact ready.counters.scratch
  rw [eq] at tape
  rw [written,count,← state_prefix D k w] at out
  exact ⟨d,lt,halt,pos,home,tape,tape.symm ▸ ready,out,space⟩

end ATL.Complexity.UnaryOutput
