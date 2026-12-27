import ATL.Complexity.ATSRoundWitnessAppend

/-! Running the request front end on all pairs. Both a complete
request lacking a valid witness and an incomplete request exit
negatively, without invoking the polynomial-time verifier. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack

def Result (k : Nat) (u z : Word) (y : Node k) : Prop :=
  (Valid k u z ∧ (front k).answer y.control = some true ∧ y.stacks out = u ++ z) ∨
  (¬Valid k u z ∧ (front k).answer y.control = some false)

def frontClock (k n m : Nat) := 4*n+m+12*(n+2)^k+6

theorem runs (k : Nat) (u z : Word) :
    ∃ y, (front k).Path (entry k u z) (frontClock k u.length z.length) y ∧
      Result k u z y := by
  cases e : readHeader u with
  | none =>
    obtain ⟨y,h,g⟩ := missing k u z u 0 e
    refine ⟨_,h.mono (by unfold frontClock; omega),.inr ⟨?_,?_⟩⟩
    · simp [Valid,e]
    · rw [g]; rfl
  | some x =>
    obtain ⟨n,v⟩ := x
    have hu := (readHeader_iff ..).mp e
    have a := header_path k u z 0 n v
    rw [← hu,Nat.zero_add] at a
    have l : n+1+v.length = u.length := by rw [hu,putHeader_length]
    have t : Valid k u z ↔ n ≤ v.length ∧ z.length = (n+2)^k := by
      rw [hu,valid_header]
    by_cases h : n ≤ v.length
    · have b := skip_path k u z n (v.take n) (v.drop n)
      rw [List.take_append_drop,List.length_take,Nat.min_eq_left h] at b
      obtain ⟨s,c⟩ := power k u z (v.drop n) n
      have p := (a.trans b).trans c
      have m := Nat.pow_le_pow_left (show n+2 ≤ u.length+2 by omega) k
      by_cases f : z.length = (n+2)^k
      · rw [← f] at p
        refine ⟨_,(p.trans (append k s u z (v.drop n))).mono ?_,.inl ⟨t.mpr ⟨h,f⟩,rfl,rfl⟩⟩
        unfold frontClock
        omega
      · obtain ⟨y,d,g⟩ := mismatch k s u z (v.drop n) _ z f
        refine ⟨_,(p.trans d).mono (by unfold frontClock; omega),
          .inr ⟨fun v => f (t.mp v).2,?_⟩⟩
        rw [g]; rfl
    · obtain ⟨y,b,g⟩ := short k u z v n n (by omega)
      refine ⟨_,(a.trans b).mono (by unfold frontClock; omega),
        .inr ⟨fun v => h (t.mp v).1,?_⟩⟩
      rw [g]; rfl

end ATL.Complexity.ATSRoundWitness
