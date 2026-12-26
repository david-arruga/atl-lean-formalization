import ATL.Complexity.ATSClauseLiteral

/-! Compact 3SAT source words for MC-011. Each clause starts with
one and contains three consecutive literals. A single zero ends
the conjunction, including the empty conjunction. No trailing
bits are accepted. The initial length scan pays for the fuel. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding Guarded

def printForm : Form → Word
  | [] => [false]
  | c :: f => true :: (rowBits c ++ printForm f)

def readForm : Nat → Word → Bill (Option Form)
  | 0, _ => ⟨none,2⟩
  | _+1, [] => ⟨none,3⟩
  | _+1, [false] => ⟨some [],4⟩
  | _+1, false :: _ :: _ => ⟨none,4⟩
  | k+1, true :: w =>
    let r := getRow w
    match r.out with
    | none => ⟨none,r.cost+5⟩
    | some (c,t) =>
      let v := readForm k t
      ⟨v.out.map (c :: ·),r.cost+v.cost+8⟩

theorem readForm_iff (k : Nat) (w : Word) (f : Form) :
    (readForm k w).out = some f ↔ f.length < k ∧ w = printForm f := by
  induction k generalizing w f with
  | zero => simp [readForm]
  | succ k ih =>
    constructor
    · intro h
      match w with
      | [] => contradiction
      | [false] => cases h; exact ⟨Nat.succ_pos _,rfl⟩
      | false :: _ :: _ => contradiction
      | true :: w =>
        rw [readForm] at h
        split at h
        · contradiction
        · rename_i c t e
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨g,a,rfl⟩ := h
          obtain ⟨l,rfl⟩ := (ih _ _).mp a
          exact ⟨Nat.succ_lt_succ l,congrArg (true :: ·) (getRow_sound e)⟩
    · rintro ⟨h,rfl⟩
      cases f with
      | nil => rfl
      | cons c f =>
        have e := (ih (printForm f) f).mpr ⟨Nat.lt_of_succ_lt_succ h,rfl⟩
        simp only [printForm,readForm,getRow_read,e,Option.map_some]

theorem readForm_cost (k : Nat) (w : Word) :
    (readForm k w).cost ≤ 8*w.length+7 := by
  induction k generalizing w with
  | zero => simp [readForm]
  | succ k ih =>
    match w with
    | [] => simp [readForm]
    | [false] => simp [readForm]
    | false :: _ :: _ => simp only [readForm,List.length_cons]; omega
    | true :: w =>
      rw [readForm,List.length_cons]
      split
      · have := getRow_cost w
        dsimp only
        omega
      · rename_i c t e
        rw [getRow_sound e,List.length_append]
        have := getRow_paid c t
        have := ih t
        dsimp only
        omega

def parse (w : Word) : Bill (Option Form) :=
  let v := readForm w.length w
  ⟨v.out,v.cost+3*w.length+2⟩

def names : Form → List Word
  | [] => []
  | c :: f => (c 0).1 :: (c 1).1 :: (c 2).1 :: names f

theorem names_length (f : Form) : (names f).length = 3*f.length := by
  induction f with
  | nil => rfl
  | cons c f ih => simp only [names,List.length_cons,ih]; omega

theorem printed_size (f : Form) :
    (printForm f).length = 2*cells (names f)+f.length+1 := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [printForm,List.length_cons,List.length_append,row_length,ih]
    simp only [names,cells,List.length_cons]
    omega

theorem parse_iff (w : Word) (f : Form) :
    (parse w).out = some f ↔ w = printForm f := by
  simp only [parse,readForm_iff]
  refine ⟨And.right,?_⟩
  rintro rfl
  exact ⟨by rw [printed_size]; omega,rfl⟩

theorem parse_cost (w : Word) : (parse w).cost ≤ 11*w.length+9 := by
  have := readForm_cost w.length w
  simp only [parse]
  omega

theorem print_injective {f g : Form} (e : printForm f = printForm g) : f = g := by
  have h := (parse_iff _ _).mpr e
  rw [(parse_iff _ f).mpr rfl] at h
  exact Option.some.inj h

end ATL.Complexity.ATSClauses.Binary
