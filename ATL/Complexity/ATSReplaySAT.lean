import ATL.Complexity.ATSSATProof

/-! MC-011. Sequential reference procedure for a SAT reply. Synchronize
each dictionary name with one certificate position and stop at the
first occurrence. Missing bits default to false. The procedure never
needs the length of the supplied certificate or any indexed access. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding Guarded ATSClauses ATSClauses.Binary

def probe (key : Word) : List Word → Word → Bill Bool
  | [], _ => ⟨false,2⟩
  | x :: xs, z =>
    let e := same x key
    let r := if e.out then (⟨z.headD false,1⟩ : Bill Bool)
      else probe key xs z.tail
    ⟨r.out,r.cost + e.cost + 12*(x.length+1)⟩

theorem probe_value (key : Word) (db : List Word) (z : Word) (m : key ∈ db) :
    (probe key db z).out = z[db.idxOf key]?.getD false := by
  induction db generalizing z with
  | nil => contradiction
  | cons x xs ih =>
    rw [probe]
    by_cases h : x = key
    · subst x
      simp only [(same_iff _ _).mpr rfl,if_true,List.idxOf_cons_self]
      cases z <;> rfl
    · have a := ih z.tail ((List.mem_cons.mp m).resolve_left (Ne.symm h))
      have b : (x == key) = false := by simp [h]
      simp only [same_iff,h,if_false,a,List.idxOf_cons,b,cond_false]
      cases z <;> simp

theorem probe_bound (key : Word) (db : List Word) (z : Word) :
    (probe key db z).cost ≤ 16*cells db+2 := by
  induction db generalizing z with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := ih z.tail
    have := same_cost x key
    rw [probe,cells]
    dsimp only
    split <;> (try dsimp only) <;> omega

def hit (db : List Word) (z : Word) (l : Lit) : Bool := (probe l.1 db z).out == l.2

def satisfiesRow (db : List Word) (z : Word) (c : Triple) : Bool :=
  hit db z (c 0) || hit db z (c 1) || hit db z (c 2)

def sweep (db : List Word) (z : Word) : Form → Bill Bool
  | [] => ⟨true,2⟩
  | c :: f =>
    let a := probe (c 0).1 db z
    let b := probe (c 1).1 db z
    let d := probe (c 2).1 db z
    let r := sweep db z f
    ⟨((a.out == (c 0).2) || (b.out == (c 1).2) || (d.out == (c 2).2)) && r.out,
      a.cost + b.cost + d.cost + 16 + r.cost⟩

theorem sweep_cons (db : List Word) (z : Word) (c : Triple) (f : Form) :
    (sweep db z (c :: f)).out = (satisfiesRow db z c && (sweep db z f).out) := rfl

theorem sweep_iff (db : List Word) (z : Word) (f : Form) :
    (sweep db z f).out = true ↔ ∀ c ∈ f, ∃ i, (probe (c i).1 db z).out = (c i).2 := by
  induction f with
  | nil => simp [sweep]
  | cons c f ih =>
    rw [sweep_cons,Bool.and_eq_true,ih,List.forall_mem_cons]
    apply and_congr_left
    intro _
    simp only [satisfiesRow,hit,Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

theorem sweep_bound (db : List Word) (z : Word) (f : Form) :
    (sweep db z f).cost ≤ f.length*(48*cells db+22)+2 := by
  induction f with
  | nil => simp [sweep]
  | cons c f ih =>
    have := probe_bound (c 0).1 db z
    have := probe_bound (c 1).1 db z
    have := probe_bound (c 2).1 db z
    rw [sweep,List.length_cons,Nat.succ_mul]
    dsimp only
    omega

/-- A fixed linear allowance covers reading the rows, collecting names,
shuttling each literal into position and resetting the input. Each probe
pays separately for its own dictionary and certificate traversals. -/
def check (q z : Word) : Bill Bool :=
  let v := parse q
  let r := match v.out with
    | none => (⟨false,1⟩ : Bill Bool)
    | some f => sweep (names f) z f
  ⟨r.out,r.cost+v.cost+64*(q.length+1)⟩

private theorem slot_value (f : Form) (p : 0 < f.length) (z : Word)
    (N : Nat) (h : (names f).length ≤ N) (j : Fin f.length) (i : Fin 3) :
    ATSSAT.assignment _ (z.take N).toArray ((pack f p).out.clause j i).1 =
      (probe ((f.get j) i).1 (names f) z).out := by
  have m := name_mem f (f.get j) (List.get_mem f j) i
  have l := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr m) h
  simp only [pack_get,rename,ATSSAT.assignment,position_val _ _ _ m,seek_eq,
    probe_value _ _ _ m, List.getElem?_toArray,List.getElem?_take_of_lt l]

private theorem on_form (f : Form) (p : 0 < f.length) (z : Word)
    (N : Nat) (h : (names f).length ≤ N) :
    (sweep (names f) z f).out =
      ATSSAT.test (pack f p).out (ATSSAT.assignment _ (z.take N).toArray) := by
  apply Bool.eq_iff_iff.mpr
  rw [sweep_iff,ATSSAT.test_iff]
  simp only [matchesSign,ATSClauses.values,slot_value f p z N h]
  simp only [pack_get,rename]
  constructor
  · intro a j
    exact a _ (List.get_mem f j)
  · intro a c m
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact a j

theorem agreement (q z : Word) :
    (check q z).out = (ATSSAT.check q (z.take q.length)).out := by
  dsimp only [check,ATSSAT.check]
  cases e : (parse q).out with
  | none => rfl
  | some f =>
    have := (dimensions e).1
    cases f with
    | nil => rfl
    | cons c f => exact on_form (c :: f) (Nat.succ_pos _) z q.length (by omega)

theorem quadratic (q z : Word) : (check q z).cost ≤ 1024*(q.length+1)^2 := by
  have a := parse_cost q
  have b : q.length+1 ≤ (q.length+1)^2 := Nat.le_self_pow (by decide) _
  dsimp only [check]
  split
  · dsimp only; omega
  · rename_i f e
    obtain ⟨c,d⟩ := dimensions e
    have v := sweep_bound (names f) z f
    have l : f.length*(48*cells (names f)+22) ≤ 48*(q.length+1)^2 := by
      rw [Nat.pow_two,Nat.mul_left_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

end ATL.Complexity.ATSReplaySAT
