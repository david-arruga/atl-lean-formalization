import ATL.Complexity.PremiseWriter

/-! Complete the uniform writer and discharge the reduction's resource obligation. -/
namespace ATL.Complexity.ChallengeBlock
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c : Nat} {w : Word} {t : Tape}

def groupBits (n a : Nat) (q : Fin (ChallengeRows.count H)) :=
  (List.finRange (tripleCount n a)).flatMap fun x =>
    PremiseWriter.bits (ChallengeRows.time q) (ChallengeRows.address q) ((triples n a).decode x)

def bits (n a H : Nat) :=
  (List.finRange (ChallengeRows.count H)).flatMap (groupBits n a)

theorem canonical (D : Machine n a) (w : Word) (H : Nat) :
    ClaimBlock.remaining D (D.circle H w) = bits n a H ++ payload := by
  simp only [ClaimBlock.remaining,SeedBlock.rows,ChallengeRows.indices,List.flatMap_assoc,
    List.flatMap_map,PremiseWriter.canonical,bits]
  rfl

def group (n a k : Nat) :=
  series (fun x => PremiseWriter.program k ((triples n a).decode x))
    (List.finRange (tripleCount n a))

def program (n a k : Nat) := RootLoop.walk (group n a k) (PairLimit.program k)

theorem run (bank : Bank c k w t 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program n a k) t t true (bits n a (deadline k w.length)) := by
  apply RootLoop.run_with (R := group n a k) (fields := groupBits n a) _ (PairLimit.boundary cap) bank
  intro q u s
  have e : PairRotate.pair (ChallengeRows.time q) (ChallengeRows.address q) = q.val :=
    Nat.div_add_mod _ _
  rw [← e] at s
  exact series_run _ _ _ (fun x => PremiseWriter.run _ _ ((triples n a).decode x) s cap)

def machine (D : Machine n a) (c k : Nat) :=
  ((ClaimBlock.machine D c k).chain (program n a k).runOn).chain (FixedOutput.machine 1 payload)

/-- First halt with the exact canonical word. The last two stages preserve the
claim writer's final storage, both head positions and peak space. -/
theorem complete (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := ClaimBlock.machine D c k
      let N := machine D c k
      ∃ b d, M.FirstHalt w b ∧ N.FirstHalt w d ∧
        N.output w d = encodeGame (instanceAt D k w) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = (M.run w b).tape ∧ Bank c k w (N.run w d).tape 0 ∧
        N.space w d = M.space w b ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := ClaimBlock.after_claims D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,b,_,hb,_,_,full,pos,head,_,bank,_,bound⟩ := all w
  obtain ⟨d,h,last,out,peak⟩ := chain_run (run bank cap) hb pos head rfl
  obtain ⟨halt,word,space,eq⟩ := FixedOutput.chain_word payload h
  rw [canonical,← List.append_assoc,← out,streamedWord_eq] at full
  have total := space.trans peak
  refine ⟨b,_,hb,halt,word.trans full.symm,?_,?_,?_,?_,total,Nat.le_trans (Nat.le_of_eq total) bound⟩
  all_goals unfold machine; rw [eq,last]; simp only [cell]
  exact bank

theorem writer (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => encodeGame (instanceAt D k w)) := by
  obtain ⟨c,all⟩ := complete D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,d,_,halt,out,_,_,_,_,_,bound⟩ := all w
  exact ⟨d,halt,bound,out⟩

theorem hard : PHard FixedLanguage ∧ PHard (fun w => modelCheck w = true) :=
  hard_of_writer writer

end ATL.Complexity.ChallengeBlock
