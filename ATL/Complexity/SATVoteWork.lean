import ATL.Complexity.SATVoteCounter

/-! Eager event accounting. One event per digit, contribution and sign,
one per live child and one per slot examination. These are abstract
events. They do not measure tape traversal or internal comparisons. -/
namespace ATL.Complexity.SATVoteWork
open Encoding SATVoteSearch SATVoteDecode SATVoteDigits SATVoteMatch

def attempt (ss parent w : List Word) {n : Nat} (v : SATVoteGuard.Votes n) :=
  let checks := (List.finRange ss.length).map fun i => test ss parent w v i.val
  (checks.all id,1+checks.length)

def profile (n : Nat) (ss parent : List Word) (rows : List (List Word)) (ds : List Nat) :=
  let v := sign n ss ds
  let tests := rows.map fun w => attempt ss parent w v
  (tests.any Prod.fst,1+ds.length+ds.length+n+(tests.map Prod.snd).sum)

def measure (n : Nat) (ss parent : List Word) (rows : List (List Word)) :=
  let k := ss.length+ss.length+1
  let ps := (List.finRange (k^n)).map fun i => profile n ss parent rows (digits k n i.val)
  (ps.all Prod.fst,(ps.map Prod.snd).sum)

variable (n : Nat) (ss parent : List Word) (rows : List (List Word))

theorem result (ds : List Nat) :
    (profile n ss parent rows ds).1 = child n ss parent rows ds := by
  unfold child
  split
  · rename_i h
    have e : ss = [] := by simpa using h
    subst ss
    cases rows <;> simp [profile,attempt]
  · simp [profile,attempt,run,List.any_map,List.all_map,Function.comp_def]

theorem agrees : (measure n ss parent rows).1 = scan n ss.length ss parent rows := by
  simp [measure,scan,List.all_map,Function.comp_def,result]

theorem constant_sum {α : Type} (xs : List α) (f : α → Nat) (a : Nat) (e : ∀ i, f i = a) :
    (xs.map f).sum = xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,e,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem charge (k i : Nat) :
    (profile n ss parent rows (digits k n i)).2 = 1+3*n+rows.length*(1+ss.length) := by
  have len : (digits k n i).length = n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [digits,List.length_cons,ih]
  simp only [profile,len,List.map_map]
  rw [constant_sum rows _ (1+ss.length) (by intro w; simp [attempt])]
  omega

theorem exact_count :
    (measure n ss parent rows).2 =
      (ss.length+ss.length+1)^n*(1+3*n+rows.length*(1+ss.length)) := by
  simp only [measure,List.map_map]
  refine Eq.trans (constant_sum _ _ (1+3*n+rows.length*(1+ss.length)) ?_) (by rw [List.length_finRange])
  intro i
  exact charge ..

end ATL.Complexity.SATVoteWork
