import ATL.Complexity.ATSReplaySATProgram

/-! Initial stack pass over every query, with an explicit rejecting
path for each malformed case. The pass retains exactly one tagged
word per occurrence, including duplicates and empty names. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack ATSClauses.Binary

def token : Word → Word
  | [] => [false]
  | b :: w => true :: b :: token w

def dict (db : List Word) := db.flatMap token

theorem token_length (w : Word) : (token w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w h => simp only [token,List.length_cons,h]; omega

theorem dict_bound (db : List Word) : (dict db).length ≤ 2*cells db := by
  induction db with
  | nil => exact Nat.le_refl _
  | cons x xs h =>
    rw [cells,dict,List.flatMap_cons,List.length_append,token_length]
    change 2*x.length+1+(dict xs).length ≤ _
    omega

variable (q z : Word)

def load (s : Q) (w r : Word) : S := cfg s w q r [] z [] [] []

theorem load_lit (i : Slot) (w r : Word) :
    match (getLit w).out with
    | none => Ends (load q z (.tag i) w r) (w.length+1) false
    | some (l,t) => path (load q z (.tag i) w r) (literal l).length
        (load q z (nextTag i) t ((token l.1).reverse ++ r)) := by
  match w with
  | [] => exact now rfl (by decide)
  | [b] =>
    have p : path (load q z (.tag i) [b] r) 1
        (load q z (if b then .digit i else .sign i) [] (b :: r)) :=
      single rfl (by intro j; cases j <;> rfl)
    apply before p (m := 1) _ (by simp)
    cases b <;> exact now rfl (by decide)
  | false :: b :: t =>
    have p : path (load q z (.tag i) (false :: b :: t) r) 1
        (load q z (.sign i) (b :: t) (false :: r)) :=
      single rfl (by intro j; cases j <;> rfl)
    exact p.trans (single rfl (by intro j; cases j <;> rfl))
  | true :: b :: t =>
    have p : path (load q z (.tag i) (true :: b :: t) r) 1
        (load q z (.digit i) (b :: t) (true :: r)) :=
      single rfl (by intro j; cases j <;> rfl)
    have v : path (load q z (.digit i) (b :: t) (true :: r)) 1
        (load q z (.tag i) t (b :: true :: r)) :=
      single rfl (by intro j; cases j <;> rfl)
    have h := load_lit i t (b :: true :: r)
    rw [getLit]
    cases e : (getLit t).out with
    | none =>
      rw [e] at h
      exact before (p.trans v) h (by simp only [List.length_cons]; omega)
    | some a =>
      obtain ⟨⟨x,s⟩,u⟩ := a
      rw [e] at h
      dsimp only [Option.map]
      simp only [token,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      exact ((p.trans v).trans h).mono (by simp only [literal,signs,List.length_cons]; omega)

def tags (c : Triple) := token (c 0).1 ++ (token (c 1).1 ++ token (c 2).1)

theorem load_row (w r : Word) :
    match (getRow w).out with
    | none => Ends (load q z (.tag .a) w r) (w.length+1) false
    | some (c,t) => path (load q z (.tag .a) w r) (rowBits c).length
        (load q z .header t ((tags c).reverse ++ r)) := by
  dsimp only [getRow]
  have x := load_lit q z .a w r
  cases a : (getLit w).out with
  | none => rw [a] at x; exact x
  | some p =>
    obtain ⟨l,u⟩ := p
    rw [a] at x
    have y := load_lit q z .b u ((token l.1).reverse ++ r)
    dsimp only
    cases b : (getLit u).out with
    | none =>
      rw [b] at y
      exact before x y (by rw [getLit_sound a,List.length_append]; omega)
    | some p =>
      obtain ⟨m,v⟩ := p
      rw [b] at y
      have j := load_lit q z .c v ((token m.1).reverse ++ ((token l.1).reverse ++ r))
      dsimp only
      cases c : (getLit v).out with
      | none =>
        rw [c] at j
        exact before (x.trans y) j (by
          rw [getLit_sound a,getLit_sound b,List.length_append,List.length_append]; omega)
      | some p =>
        obtain ⟨n,t⟩ := p
        rw [c] at j
        dsimp only [Option.map]
        have e : tags (three l m n) = token l.1 ++ (token m.1 ++ token n.1) := rfl
        have d : rowBits (three l m n) = literal l ++ (literal m ++ literal n) := rfl
        simp only [e,d,List.reverse_append,List.append_assoc,List.length_append]
        exact ((x.trans y).trans j).mono (by omega)

theorem load_all (k : Nat) (w r : Word) (le : w.length ≤ k) :
    match (readForm k w).out with
    | none => Ends (load q z .header w r) (w.length+1) false
    | some f => path (load q z .header w r) (w.length+1)
        (load q z (.restoreBook .c true) [] ((dict (names f)).reverse ++ r)) := by
  induction k generalizing w r with
  | zero =>
    have h : w = [] := by simpa using le
    subst w
    exact now rfl (by decide)
  | succ k ih =>
    match w with
    | [] => exact now rfl (by decide)
    | false :: t =>
      have x : path (load q z .header (false :: t) r) 1
          (load q z .trailing t r) := single rfl (by intro j; cases j <;> rfl)
      cases t with
      | nil => exact x.trans (single rfl (by intro j; cases j <;> rfl))
      | cons b t =>
        exact before x (now (n := 1) rfl (by decide)) (by simp only [List.length_cons]; omega)
    | true :: t =>
      have x : path (load q z .header (true :: t) r) 1
          (load q z (.tag .a) t r) := single rfl (by intro j; cases j <;> rfl)
      have y := load_row q z t r
      rw [readForm]
      cases a : (getRow t).out with
      | none =>
        rw [a] at y
        exact before x y (by simp only [List.length_cons]; omega)
      | some p =>
        obtain ⟨c,u⟩ := p
        rw [a] at y
        have len : t.length = (rowBits c).length + u.length := by
          rw [getRow_sound a,List.length_append]
        have j := ih u ((tags c).reverse ++ r) (by simp only [List.length_cons] at le; omega)
        dsimp only
        cases b : (readForm k u).out with
        | none =>
          rw [b] at j
          exact before (x.trans y) j (by simp only [List.length_cons]; omega)
        | some f =>
          rw [b] at j
          dsimp only [Option.map]
          have e : dict (names (c :: f)) = tags c ++ dict (names f) := by
            simp only [dict,names,tags,List.flatMap_cons,List.append_assoc]
          rw [e,List.reverse_append,List.append_assoc]
          exact ((x.trans y).trans j).mono (by simp only [List.length_cons]; omega)

end ATL.Complexity.ATSReplaySAT
