import ATL.Complexity.ATSReplaySATCompare

/-! A dictionary miss consumes at most one certificate bit, then
rebuilds the key from the prefix just compared. A hit restores both
resources. The bit returned is always the first occurrence's bit. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack ATSClauses.Binary

def storeBit (z h : Word) : Word :=
  match z with
  | [] => h
  | b :: _ => b :: h

theorem store_length (z h : Word) : (storeBit z h).length ≤ h.length+1 := by
  cases z <;> simp [storeBit]

theorem store_restore (z h : Word) :
    (storeBit z h).reverse ++ z.tail = h.reverse ++ z := by
  cases z <;> simp [storeBit]

theorem miss (l : Label) (w r d z h k : Word) (n : Nat) :
    path (work (.judge l false) w r d z h (k.drop n) (k.take n).reverse) (n+2)
      (work (.compareTag l true) w r d z.tail (storeBit z h) k []) := by
  have p : path (work (.judge l false) w r d z h (k.drop n) (k.take n).reverse) 1
      (work (.reset l) w r d z.tail (storeBit z h) (k.drop n) (k.take n).reverse) := by
    cases z <;> exact single rfl (by intro j; cases j <;> rfl)
  have v := p.trans (reset l w r d z.tail (storeBit z h) (k.drop n) (k.take n).reverse)
  rw [List.reverse_reverse,List.take_append_drop] at v
  exact v.mono (by rw [List.length_reverse,List.length_take]; omega)

def verdict (l : Label) (b : Bool) : Q := nextLit l.1 (l.2.1 || (b == l.2.2))

theorem found (l : Label) (w r d z h k : Word) :
    path (work (.judge l true) w r d z h [] k.reverse)
      (k.length+h.length+r.length+4)
      (home (verdict l (z.headD false)) w (r.reverse ++ d) (h.reverse ++ z)) := by
  have p : path (work (.judge l true) w r d z h [] k.reverse) 1
      (work (.drain l.1 (l.2.1 || (z.headD false == l.2.2))) w r d z h [] k.reverse) := by
    cases z <;> exact single rfl (by intro j; cases j <;> rfl)
  exact (p.trans (drain _ _ _ _ _ _ _ _)).mono (by rw [List.length_reverse]; omega)

theorem search (l : Label) (w k : Word) (db : List Word) (r z h : Word) (m : k ∈ db) :
    path (work (.compareTag l true) w r (dict db) z h k [])
      (12*cells db + r.length + h.length + 10)
      (home (verdict l (probe k db z).out) w (r.reverse ++ dict db) (h.reverse ++ z)) := by
  induction db generalizing r z h with
  | nil => contradiction
  | cons x xs ih =>
    have p := compare_name l w (dict xs) z h x true r k []
    rw [Bool.true_and,List.append_nil] at p
    have d : dict (x :: xs) = token x ++ dict xs := rfl
    rw [d,probe,cells]
    by_cases sameName : x = k
    · subst x
      rw [decide_eq_true rfl,List.take_length,List.drop_length] at p
      rw [if_pos ((same_iff _ _).mpr rfl)]
      have v := p.trans (found l w _ _ z h k)
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at v
      exact v.mono (by rw [List.length_append,List.length_reverse,token_length]; omega)
    · rw [decide_eq_false sameName] at p
      rw [if_neg (fun e => sameName ((same_iff _ _).mp e))]
      have j := miss l w ((token x).reverse ++ r) (dict xs) z h k x.length
      have u := ih ((token x).reverse ++ r) z.tail (storeBit z h)
        ((List.mem_cons.mp m).resolve_left (Ne.symm sameName))
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc,store_restore] at u
      exact ((p.trans j).trans u).mono (by
        rw [List.length_append,List.length_reverse,token_length]
        have := store_length z h
        omega)

end ATL.Complexity.ATSReplaySAT
