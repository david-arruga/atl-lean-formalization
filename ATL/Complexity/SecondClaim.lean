import ATL.Complexity.FirstClaim

/-! Claim ID 4 needs an actual input test. Its control is zero even when the
source machine starts elsewhere. -/
namespace ATL.Complexity.SecondClaim
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c : Nat} {w : Word} {t : Tape}

def proposal (D : Machine n a) : Cell n a := ⟨.blank,some (RootTarget.control D)⟩

def second (D : Machine n a) (H : Nat) :=
  (states n a H).encode (.claim 0 (FirstClaim.origin H) (proposal D))

theorem number (D : Machine n a) (H : Nat) : (second D H).val = 4 := by
  rw [second,ClaimAdvance.claim_number]
  simp only [FirstClaim.origin,Nat.mul_zero,Fin.val_zero,Nat.zero_add]
  rfl

theorem order (D : Machine n a) (H : Nat) :
    (ClaimRows.indices n a H).tail = second D H :: (ClaimRows.indices n a H).drop 2 := by
  have two : 1 < claims n a H := by
    have hc : 2 ≤ cellCount n a :=
      Nat.le_trans (by decide : 2 ≤ 3*1) (Nat.mul_le_mul (by omega) (by omega))
    have hw : 1 ≤ Circular.width H := PairTraversal.width_pos _
    exact Nat.le_trans (by decide : 2 ≤ 1*(1*2))
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hw hc))
  have lt : 1 < (List.finRange (claims n a H)).length := by rwa [List.length_finRange]
  have e := congrArg (List.map (ClaimRows.globalId (n := n) (a := a) (H := H)))
    (List.drop_eq_getElem_cons lt)
  have idEq : ClaimRows.globalId (n := n) (a := a) (H := H)
      ((List.finRange (claims n a H))[1]'lt) = second D H := by
    apply Fin.ext
    rw [number,List.getElem_finRange]
    rfl
  rw [List.map_cons,idEq,List.map_drop,List.map_drop] at e
  rw [ClaimRows.ordered]
  simpa using e

def answer (D : Machine n a) (bit : Option Bool) :=
  bit.isNone && decide (D.start.val = 0)

theorem matches_iff (D : Machine n a) (H : Nat) (w : Word) :
    (D.circle H w).seed (FirstClaim.origin H) = proposal D ↔
      w = [] ∧ D.start.val = 0 := by
  change (⟨Machine.initialTape w 0,some D.start⟩ : Cell n a) = proposal D ↔ _
  have ctrl : D.start = RootTarget.control D ↔ D.start.val = 0 := Fin.ext_iff
  cases w <;> simp [Machine.initialTape,proposal,ctrl]

theorem row_eq (D : Machine n a) (H : Nat) (w : Word) :
    ((input D (D.circle H w)).rows (second D H)).bits =
      FirstClaim.row n a H (answer D w[0]?) := by
  rw [second,FirstClaim.canonical]
  have e : decide ((D.circle H w).seed (FirstClaim.origin H) = proposal D) =
      answer D w[0]? := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,matches_iff]
    cases w <;> simp [answer]
  rw [e]

def test (D : Machine n a) :=
  ProbeDispatch.Branch.routine (InputLookup.step 2) (fun o => pureFlag (answer D o))

theorem test_run (D : Machine n a) (bank : Bank c k w t 0) :
    Exec (0 : Position w) (offset c 3 w) (offset c 5 w) (test D) t t (answer D w[0]?) := by
  obtain ⟨v,scan,_,clear,F⟩ := InputLookup.lookup 0 (by decide : 3 < 5) (by decide)
    bank.valid List.length_replicate bank.ready.counters.scratch
  have same := ClaimAddress.restore bank.ready.counters.scratch clear
    (fun _ _ _ => rfl) F
  rw [same,Fin.val_zero,Nat.zero_add,Transfer.zeros] at scan
  exact ProbeDispatch.Branch.execute _ (fun o => pureFlag (answer D o)) scan
    (pure_exec _ (by unfold offset; omega))

def suffixWord (D : Machine n a) (G : Board n a H) :=
  ((ClaimRows.indices n a H).drop 2 ++ ChallengeRows.indices n a H).flatMap
    (fun j => ((input D G).rows j).bits) ++ payload

theorem split (D : Machine n a) (H : Nat) (w : Word) :
    FirstClaim.suffixWord D (D.circle H w) =
      FirstClaim.row n a H (answer D w[0]?) ++ suffixWord D (D.circle H w) := by
  unfold FirstClaim.suffixWord
  rw [order D,List.cons_append]
  let rest := ((ClaimRows.indices n a H).drop 2 ++ ChallengeRows.indices n a H).flatMap
    (fun j => ((input D (D.circle H w)).rows j).bits)
  change (((input D (D.circle H w)).rows (second D H)).bits ++ rest) ++ payload = _
  rw [row_eq,List.append_assoc]
  rfl

def program (D : Machine n a) (k : Nat) :=
  Control.branch (test D) (FirstClaim.program n a k)

theorem run (D : Machine n a) (bank : Bank c k w t 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program D k) t t true
      (FirstClaim.targets n a (deadline k w.length) (answer D w[0]?)) := by
  have arm : Call (0 : Position w) (offset c 5 w)
      (FirstClaim.program n a k (answer D w[0]?)) t t true
      (FirstClaim.targets n a (deadline k w.length) (answer D w[0]?)) :=
    series_run _ _ _ (fun _ => SinkRows.index_run _ bank cap)
  exact branch (FirstClaim.program n a k) (quiet (test_run D bank)) arm

def cut (n a H : Nat) := FirstClaim.cut n a H + FirstClaim.size n a H

def machine (D : Machine n a) (c k : Nat) :=
  ((FirstClaim.machine D c k).chain (FixedOutput.machine 1 (FirstClaim.header n a))).chain
    (program D k).runOn

theorem after_second (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := FirstClaim.machine D c k
      let N := machine D c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ b d, M.FirstHalt w b ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (cut n a H) ∧
        (N.output w d).length = cut n a H ∧
        streamedWord D k w = N.output w d ++ suffixWord D (D.circle H w) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = (M.run w b).tape ∧ Bank c k w (N.run w d).tape 0 ∧
        N.space w d = M.space w b ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := FirstClaim.after_first D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,b,_,hb,_,len,full,pos,head,_,bank,_,bound⟩ := all w
  obtain ⟨h,out,space,eq⟩ := FixedOutput.chain_word (FirstClaim.header n a) hb
  obtain ⟨d,halt,last,o,peak⟩ := chain_run (run D bank cap) h
    (by rw [eq]; exact pos) (by rw [eq]; exact head) (by rw [eq])
  rw [out,List.append_assoc,← FirstClaim.row] at o
  rw [split,← List.append_assoc,← o] at full
  have sz := congrArg List.length o
  rw [List.length_append,len,FirstClaim.row_length] at sz
  have total := peak.trans space
  refine ⟨cap,b,d,hb,halt,?_,sz,full,?_,?_,?_,?_,total,Nat.le_trans (Nat.le_of_eq total) bound⟩
  · unfold cut machine
    rw [← sz,full,List.take_left]
  all_goals unfold machine; rw [last]; simp only [cell]
  exact bank

theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (encodeGame (instanceAt D k w)).take
      (cut n a (deadline k w.length))) := by
  obtain ⟨c,all⟩ := after_second D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,d,_,halt,out,_,_,_,_,_,_,_,bound⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,bound,out⟩

end ATL.Complexity.SecondClaim
