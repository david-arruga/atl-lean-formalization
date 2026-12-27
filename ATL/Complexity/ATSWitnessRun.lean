import ATL.Complexity.ATSWitnessHeader

/-! A total stack path on arbitrary query and certificate words.
The output on success is exactly the paired input to the original
polynomial verifier. No external extraction or padding cleanup is
needed. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack ATSVerifier.Family

def Result (k : Nat) (q : Word) (v : Option Word) (y : Node k) : Prop :=
  match v with
  | none => (program k).answer y.control = some false
  | some w => (program k).answer y.control = some true ∧ y.stacks out = pair q w

theorem suffix (k : Nat) (s : Data) (q z : Word) :
    ∃ y, (program k).Path (header k s q z ((q.length+2)^k) 0)
      (2*q.length+3*z.length+5) y ∧ Result k q (parse k q z) y := by
  simp only [parse,bind]
  cases e : readHeader z with
  | none =>
    obtain ⟨y,h,g⟩ := missing k s q z ((q.length+2)^k) 0 e
    refine ⟨_,h.mono (by omega),?_⟩
    change (program k).answer y.control = _
    rw [g]
    rfl
  | some x =>
    obtain ⟨n,u⟩ := x
    rw [(readHeader_iff ..).mp e,putHeader_length]
    simp only [Option.bind_some]
    by_cases h : n ≤ (q.length+2)^k
    · have a := within k s q u n ((q.length+2)^k-n) 0
      rw [Nat.sub_add_cancel h,Nat.zero_add] at a
      by_cases l : n ≤ u.length
      · rw [if_pos ⟨h,l⟩]
        have b := pack k (bank s ((q.length+2)^k-n)) q (u.take n) (u.drop n)
        rw [List.take_append_drop,List.length_take,Nat.min_eq_left l] at b
        exact ⟨_,(a.trans b).mono (by omega),rfl,rfl⟩
      · rw [if_neg (fun m => l m.2)]
        obtain ⟨y,b,g⟩ := short k (bank s ((q.length+2)^k-n)) q u [] n (by omega)
        refine ⟨_,(a.trans b).mono (by omega),?_⟩
        change (program k).answer y.control = _
        rw [g]
        rfl
    · rw [if_neg (fun m => h m.1)]
      obtain ⟨y,b,g⟩ := over k s q u n ((q.length+2)^k) 0 (by omega)
      refine ⟨_,b.mono (by omega),?_⟩
      change (program k).answer y.control = _
      rw [g]
      rfl

theorem cost (k n m : Nat) :
    n+1+12*(n+2)^k+1 + (2*n+3*m+5) ≤ (n+m+2)^(exponent k) := by
  have a : n+m+2 ≤ (n+m+2)^(k+1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show n+m+2 > 0 by omega)
      (show 1 ≤ k+1 by omega)
  have b := Nat.mul_le_mul_left ((n+m+2)^(k+1))
    (Nat.pow_le_pow_left (show 2 ≤ n+m+2 by omega) 5)
  have c := Nat.pow_le_pow_left (show n+2 ≤ n+m+2 by omega) k
  have d := Nat.pow_le_pow_right (show n+m+2 > 0 by omega) (show k ≤ k+1 by omega)
  rw [exponent,show k+6=k+1+5 by omega,Nat.pow_add (n+m+2) (k+1) 5]
  omega

theorem runs (k : Nat) (q z : Word) :
    ∃ t ≤ (q.length+z.length+2)^(exponent k),
      let y := (program k).runFrom (entry k q z) t
      match parse k q z with
      | none => (program k).answer y.control = some false
      | some w => (program k).answer y.control = some true ∧ y.stacks out = pair q w := by
  obtain ⟨s,a⟩ := power k q z
  obtain ⟨y,b,e⟩ := suffix k s q z
  obtain ⟨t,h,r⟩ := (a.trans b).mono (cost ..)
  refine ⟨t,h,?_⟩
  rw [r]
  cases f : parse k q z <;> rw [f] at e <;> exact e

end ATL.Complexity.ATSOracleTape.Witness
