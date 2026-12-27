import ATL.Complexity.ATSReplaySATSearch

/-! The second pass walks each outer literal once, supplying a
separate restoring dictionary search at each of its three slots. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack ATSClauses.Binary

theorem grab (i : Slot) (ok s : Bool) (w d z k u : Word) :
    path (work (.grab i ok) (signs s k ++ w) [] d z [] [] u) (signs s k).length
      (work (.reset (i,ok,s)) w [] d z [] [] (k.reverse ++ u)) := by
  induction k generalizing u with
  | nil =>
    have p : path (work (.grab i ok) (signs s [] ++ w) [] d z [] [] u) 1
        (work (.grabSign i ok) (s :: w) [] d z [] [] u) :=
      single rfl (by intro j; cases j <;> rfl)
    exact p.trans (single rfl (by intro j; cases j <;> rfl))
  | cons b k ih =>
    have p : path (work (.grab i ok) (signs s (b :: k) ++ w) [] d z [] [] u) 1
        (work (.grabDigit i ok) (b :: (signs s k ++ w)) [] d z [] [] u) :=
      single rfl (by intro j; cases j <;> rfl)
    have v : path (work (.grabDigit i ok) (b :: (signs s k ++ w)) [] d z [] [] u) 1
        (work (.grab i ok) (signs s k ++ w) [] d z [] [] (b :: u)) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((p.trans v).trans (ih (b :: u))).mono (by rw [signs,List.length_cons,List.length_cons]; omega)

theorem one (i : Slot) (ok : Bool) (w : Word) (db : List Word) (z : Word)
    (a : Lit) (m : a.1 ∈ db) :
    path (home (.grab i ok) (literal a ++ w) (dict db) z)
      (3*a.1.length + 12*cells db + 13)
      (home (nextLit i (ok || hit db z a)) w (dict db) z) := by
  have p := grab i ok a.2 w (dict db) z a.1 []
  rw [List.append_nil] at p
  have v := reset (i,ok,a.2) w [] (dict db) z [] [] a.1.reverse
  rw [List.reverse_reverse,List.append_nil] at v
  have j := search (i,ok,a.2) w a.1 db [] z [] m
  exact ((p.trans v).trans j).mono (by rw [List.length_reverse,signs_length]; simp only [List.length_nil]; omega)

theorem clause (w : Word) (db : List Word) (z : Word) (c : Triple) (m : ∀ i, (c i).1 ∈ db) :
    path (home .row (true :: (rowBits c ++ w)) (dict db) z)
      (3*(rowBits c).length + 36*cells db + 40)
      (home (if satisfiesRow db z c then .row else .halt false) w (dict db) z) := by
  have p : path (home .row (true :: (rowBits c ++ w)) (dict db) z) 1
      (home (.grab .a false) (rowBits c ++ w) (dict db) z) :=
    single rfl (by intro j; cases j <;> rfl)
  have x := one .a false (literal (c 1) ++ (literal (c 2) ++ w)) db z (c 0) (m 0)
  have y := one .b (hit db z (c 0)) (literal (c 2) ++ w) db z (c 1) (m 1)
  have j := one .c (hit db z (c 0) || hit db z (c 1)) w db z (c 2) (m 2)
  rw [Bool.false_or] at x
  have eq : rowBits c ++ w = literal (c 0) ++ (literal (c 1) ++ (literal (c 2) ++ w)) := by
    simp only [rowBits,List.append_assoc]
  rw [eq] at p ⊢
  exact (((p.trans x).trans y).trans j).mono (by rw [row_length]; omega)

theorem rows (db : List Word) (z : Word) (f : Form) (m : ∀ c ∈ f, ∀ i, (c i).1 ∈ db) :
    Ends (home .row (printForm f) (dict db) z)
      (3*(printForm f).length + f.length*(36*cells db+40)+1) (sweep db z f).out := by
  induction f with
  | nil => exact now rfl (by omega)
  | cons c f ih =>
    rw [List.forall_mem_cons] at m
    have p := clause (printForm f) db z c m.1
    rw [sweep_cons,printForm,List.length_cons,List.length_cons,Nat.add_mul f.length 1,Nat.one_mul,List.length_append]
    cases e : satisfiesRow db z c with
    | false =>
      rw [e,if_neg (by decide)] at p
      exact ⟨_,p.mono (by omega),rfl⟩
    | true =>
      rw [e,if_pos rfl] at p
      rw [Bool.true_and]
      exact before p (ih m.2) (by omega)

end ATL.Complexity.ATSReplaySAT
