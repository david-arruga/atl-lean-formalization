import ATL.Complexity.ChallengeRows

/-! Emit a fixed word from finite control, including the two leading
headers of the explicit reachability instance. -/
namespace ATL.Complexity.FixedOutput
open Transducer Encoding

/-- Each position has one instruction. The last label is already halted,
so the empty word needs no tick. -/
def machine (a : Nat) (bits : Word) : Transducer (bits.length+1) a where
  start := 0
  halt q := decide (q.val = bits.length)
  transition q _ s :=
    ⟨⟨min (q.val+1) bits.length,by omega⟩,.stay,s,.stay,bits[q.val]?⟩

variable {a n : Nat} {w : Word} {M : Transducer n a}

/-- The fixed word is a control parameter, independent of the input. -/
theorem one_tick (bits : Word) (x : Internal (bits.length+1) a w)
    (live : x.control.val < bits.length) :
    (machine a bits).tick x =
      (⟨⟨x.control.val+1,by omega⟩,x.input,x.head,x.tape⟩,some bits[x.control.val]) := by
  have keep : (fun j => if j = x.head then x.tape x.head else x.tape j) = x.tape := by
    funext j
    by_cases h : j = x.head <;> simp [h]
  simp [tick,machine,Nat.ne_of_lt live,Nat.min_eq_left live,shift,move,keep,
    List.getElem?_eq_getElem live]

/-- Every prefix is observable after exactly its length in ticks.
The host can redirect the last control to a subsequent program. -/
theorem progress (bits : Word) {f : Fin (bits.length+1) → Fin n}
    (sim : M.Simulates (machine a bits) f) {b : Nat}
    (entry : (M.run w b).control = f 0) (j : Nat) (le : j ≤ bits.length) :
    M.run w (b+j) = ⟨f ⟨j,Nat.lt_succ_of_le le⟩,(M.run w b).input,(M.run w b).head,(M.run w b).tape⟩ ∧
    M.output w (b+j) = M.output w b ++ bits.take j ∧
    M.space w (b+j) = M.space w b := by
  induction j with
  | zero =>
    simp only [Nat.add_zero,List.take_zero,List.append_nil,and_self,and_true]
    rw [← show (M.run w b).control = f ⟨0,by omega⟩ from entry]
  | succ j ih =>
    obtain ⟨state,out,bound⟩ := ih (by omega)
    let x : Internal (bits.length+1) a w :=
      ⟨⟨j,by omega⟩,(M.run w b).input,(M.run w b).head,(M.run w b).tape⟩
    have lt : x.control.val < bits.length := le
    have live : (machine a bits).halt x.control = false := by
      simp [machine,Nat.ne_of_lt lt]
    have step := sim x live
    rw [one_tick bits x lt] at step
    have eq : M.run w (b+j) = relabel f x := state
    have next : M.run w (b+(j+1)) =
        ⟨f ⟨j+1,Nat.lt_succ_of_le le⟩,(M.run w b).input,(M.run w b).head,(M.run w b).tape⟩ := by
      rw [← Nat.add_assoc,run,eq,step]
      rfl
    refine ⟨next,?_,?_⟩
    · rw [← Nat.add_assoc,output,out,eq,step,List.take_succ_eq_append_getElem le,
        List.append_assoc]
      rfl
    · rw [← Nat.add_assoc,space,bound,Nat.add_assoc,next]
      exact Nat.max_eq_left (M.head_lt w b)

theorem standalone (a : Nat) (bits w : Word) :
    let N := machine a bits
    N.FirstHalt w bits.length ∧ N.output w bits.length = bits ∧
      N.space w bits.length = 1 ∧
      N.run w bits.length = ⟨Fin.last bits.length,0,0,fun _ => .blank⟩ := by
  intro N
  have sim : N.Simulates (machine a bits) id := by intro v z _; rfl
  have run := progress bits (w := w) (b := 0) sim rfl
  simp only [Nat.zero_add] at run
  obtain ⟨eq,out,space⟩ := run _ (Nat.le_refl _)
  refine ⟨⟨?_,?_⟩,?_,space,eq⟩
  · unfold Halted
    rw [eq]
    exact decide_eq_true rfl
  · intro j lt
    unfold Halted
    rw [(run j (Nat.le_of_lt lt)).1]
    exact fun h => (Nat.ne_of_lt lt) (of_decide_eq_true h)
  · simpa [output] using out

variable {b : Nat}

theorem handoff (bits : Word) (first : M.FirstHalt w b) :
    let N := M.chain (machine a bits)
    N.run w b = ⟨rightLabel n (0 : Fin (bits.length+1)),(M.run w b).input,
      (M.run w b).head,(M.run w b).tape⟩ ∧
      N.output w b = M.output w b ∧ N.space w b = M.space w b := by
  obtain ⟨eq,out,space⟩ := Simulates.prefix (chain_left M (machine a bits)) rfl
    first b (Nat.le_refl _)
  refine ⟨?_,out,space⟩
  rw [eq]
  have halted := first.1
  unfold Halted at halted
  simp only [relabel,leftLabel,halted,if_true]
  rfl

theorem chain_prefix (bits : Word) (first : M.FirstHalt w b)
    (j : Nat) (le : j ≤ bits.length) :
    let N := M.chain (machine a bits)
    N.run w (b+j) = ⟨rightLabel n (⟨j,Nat.lt_succ_of_le le⟩ : Fin (bits.length+1)),
      (M.run w b).input,(M.run w b).head,(M.run w b).tape⟩ ∧
      N.output w (b+j) = M.output w b ++ bits.take j ∧
      N.space w (b+j) = M.space w b := by
  obtain ⟨eq,out,space⟩ := handoff bits first
  have run := progress bits (w := w) (b := b) (chain_right M (machine a bits))
    (congrArg Internal.control eq) j le
  rw [eq,out,space] at run
  exact run

theorem chain_word (bits : Word) (first : M.FirstHalt w b) :
    let N := M.chain (machine a bits)
    let d := b + bits.length
    N.FirstHalt w d ∧ N.output w d = M.output w b ++ bits ∧
      N.space w d = M.space w b ∧
      N.run w d = ⟨rightLabel n (Fin.last bits.length),(M.run w b).input,
        (M.run w b).head,(M.run w b).tape⟩ := by
  obtain ⟨eq,out,space⟩ := chain_prefix bits first _ (Nat.le_refl _)
  rw [List.take_length] at out
  refine ⟨⟨?_,?_⟩,out,space,eq⟩
  · unfold Halted
    rw [eq]
    simp [chain,rightLabel,machine]
  · intro s lt
    unfold Halted
    by_cases early : s < b
    · have eq' := (Simulates.prefix (chain_left M (machine a bits)) rfl first s
        (Nat.le_of_lt early)).1
      have live := first.2 s early
      unfold Halted at live
      rw [eq']
      simp [relabel,leftLabel,live,chain,(M.run w s).control.isLt]
    · have small : s-b < bits.length := by omega
      have state := (chain_prefix bits first (s-b) (Nat.le_of_lt small)).1
      rw [Nat.add_sub_of_le (by omega : b ≤ s)] at state
      rw [state]
      simp [chain,rightLabel,machine,Nat.ne_of_lt small]

open ClaimGame ClaimGame.Stream Adjacent

/-- Two players and one atom in the fixed-query reduction. -/
def headers : Word := putHeader 2 [] ++ putHeader 1 []

theorem header_bits : headers = [true,true,false,true,false] := rfl

theorem header_fold {σ : Type} (emit : σ → Bool → σ) (z : σ) :
    headers.foldl emit z = header emit 1 (header emit 2 z) := by
  rw [headers,List.foldl_append,header_eq,header_eq]

/-- These fields still depend on the input. This definition specifies
the bits between the fixed words, without compiling them into control. -/
def middle (x : GameInput) : Word :=
  Block.positive.bits x.states ++
    ((Block.index x.states.val).bits x.start ++
      ((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows)

theorem split_stream {r s : Nat} (D : Machine r s) (k : Nat) (w : Word) :
    streamedWord D k w = headers ++ middle (instanceAt D k w) ++ payload := by
  rw [streamedWord_eq,encodeGame,headers,middle]
  simp only [List.append_assoc]
  rfl

theorem stream_prefix {r s : Nat} (D : Machine r s) (k : Nat) (w : Word) :
    (streamedWord D k w).take 5 = headers := by
  rw [split_stream,List.append_assoc,List.take_append_of_le_length (by decide : 5 ≤ headers.length)]
  rfl

/-- Start with a blank tape. After initialization the first five output
bits take five ticks and leave both counters ready for the next field. -/
def beginFrame (c k : Nat) := (ClaimInit.machine c k).chain (machine 1 headers)

theorem first_headers {r s : Nat} (D : Machine r s) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let N := beginFrame c k
      ceiling r s (deadline k w.length) < 2^widthAt c w ∧
      ∃ v, I.FirstHalt w v ∧ N.FirstHalt w (v+5) ∧
        N.output w (v+5) = (streamedWord D k w).take 5 ∧
        (N.run w (v+5)).input = 0 ∧ (N.run w (v+5)).head = offset c 4 w ∧
        (N.run w (v+5)).tape = (I.run w v).tape ∧
        ClaimInit.Ready c k w (N.run w (v+5)).tape 0 0 ∧
        N.space w (v+5) = I.space w v ∧
        N.space w (v+5) ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := ClaimInit.first_claim r s k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,hv,pos,head,ready,out,bound⟩ := all w
  obtain ⟨first,o,budget,eq⟩ := chain_word headers hv
  rw [out,List.nil_append] at o
  refine ⟨cap,v,hv,first,?_,?_,?_,?_,?_,budget,Nat.le_trans (Nat.le_of_eq budget) bound⟩
  · rw [stream_prefix]
    exact o
  all_goals unfold beginFrame; simp only [show 5 = headers.length from rfl,eq]
  · exact pos
  · exact head
  · exact ready

/-- Conditional final step. A preceding writer must already have
produced the exact headers and the entire input-dependent middle. -/
theorem append_payload {r s : Nat} (D : Machine r s) (k : Nat)
    (first : M.FirstHalt w b)
    (written : M.output w b = headers ++ middle (instanceAt D k w)) :
    let N := M.chain (machine a payload)
    let d := b + payload.length
    N.FirstHalt w d ∧ N.output w d = streamedWord D k w ∧
      N.space w d = M.space w b ∧
      N.run w d = ⟨rightLabel n (Fin.last payload.length),(M.run w b).input,
        (M.run w b).head,(M.run w b).tape⟩ := by
  rw [split_stream,← written]
  exact chain_word payload first

end ATL.Complexity.FixedOutput
