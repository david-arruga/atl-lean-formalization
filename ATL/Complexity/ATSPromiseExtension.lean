import ATL.Complexity.ATSPromisePair

/-! A clocked extension theorem for pair computations. The indexing
type may include validity evidence. The two physical ports contain
only the question and certificate, with no validity bit. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSStack ATSVerifier.Family ATSRetained
variable {X : Type} (w z : X → Word)

def pairs : Family.Context X where
  size x := (pair (w x) (z x)).length
  Port := Bool
  data x := split (w x) (z x)
  bound := by
    refine ⟨1,fun x i => ?_⟩
    rw [pair,putHeader_length,List.length_append,Nat.pow_one]
    cases i <;> simp [split] <;> omega

theorem pairBound (u v : Word) (d : Nat) :
    let N := (pair u v).length
    3*(u.length+1)+1+((N+2)^d+1+1) ≤ (N+2)^(max 3 (max d 0+2)+2) := by
  intro N
  have a : u.length ≤ N := by unfold N; rw [pair,putHeader_length,List.length_append]; omega
  have b : 3*(u.length+1) ≤ (N+2)^3 := by
    have e := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (by decide : 3 ≤ 2^2) e)
      (show u.length+1 ≤ N+2 by omega)) (Nat.le_refl _)
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right b 1)
    (ATSOracleTape.Setup.feed_bound N d 0)) (ATSOracleTape.Setup.feed_bound N 3 _)

theorem extension {b : X → Bool} (h : Family.Bit (pairs w z) b) :
    ∃ V : Language, InP V ∧ ∀ x, V (pair (w x) (z x)) ↔ b x = true := by
  obtain ⟨Q,K,lq,lk,P,wire,out,d,g⟩ := h
  let R := P.join finish (fun _ => true) out
  let links := Program.mirror out (none : Option Bool) wire
  let S := ATSPairSAT.reader.join R (fun _ => true) (route links)
  let start := Program.mirror (route links) none raw
  let e := max 3 (max d 0+2)+2
  refine ⟨language S start e,polynomial S start e,fun x => ?_⟩
  obtain ⟨y,a,yes,eq⟩ := g x
  obtain ⟨t,path,ok⟩ := readBit P out (b:=b x) a yes eq
  have p : R.Path (R.enter links (split (w x) (z x)))
      (((pair (w x) (z x)).length+2)^d+1+1) t := by
    unfold R links
    erw [Program.enter_before P wire _ finish (fun _ => true) out _ rfl]
    exact path
  obtain ⟨q,f,v⟩ := readPair R links (w x) (z x) p ok
  exact agree S start e _ _ (f.mono (pairBound (w x) (z x) d)) v

end ATL.Complexity.ATSPromise
