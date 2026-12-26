import ATL.Encoding.ListedCertCorrect

/-! MC-011. A binary certificate concatenates one unary position
per player in increasing player order. Position i uses i ones and
a zero. The decoder rejects truncation and trailing data. The sum
of legal block lengths is at most the number of menu positions. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded

def bits : List Nat → Word
  | [] => []
  | i :: is => List.replicate i true ++ false :: bits is

def digit : Word → Bill (Option (Nat × Word))
  | [] => ⟨none,2⟩
  | false :: xs => ⟨some (0,xs),4⟩
  | true :: xs =>
    let t := digit xs
    ⟨t.out.map (fun p => (p.1+1,p.2)),t.cost+5⟩

theorem digit_read (i : Nat) (xs : Word) :
    (digit (List.replicate i true ++ false :: xs)).out = some (i,xs) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.cons_append,digit]; simp only [ih,Option.map_some]

theorem digit_sound {xs ys : Word} {i : Nat} (h : (digit xs).out = some (i,ys)) :
    xs = List.replicate i true ++ false :: ys := by
  induction xs generalizing i ys with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | false => cases h; rfl
    | true =>
      simp only [digit,Option.map_eq_some_iff] at h
      obtain ⟨⟨j,z⟩,e,g⟩ := h
      cases g
      rw [ih e,List.replicate_succ,List.cons_append]

theorem digit_cost (xs : Word) : (digit xs).cost ≤ 5*xs.length+2 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => cases a <;> simp only [digit,List.length_cons] <;> omega

theorem digit_paid (i : Nat) (xs : Word) :
    (digit (List.replicate i true ++ false :: xs)).cost = 5*i+4 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.cons_append,digit]; simp only [ih]; omega

def parse : Nat → Word → Bill (Option (List Nat))
  | 0, [] => ⟨some [],3⟩
  | 0, _ :: _ => ⟨none,3⟩
  | n+1, xs =>
    let d := digit xs
    match d.out with
    | none => ⟨none,d.cost+3⟩
    | some (i,ys) =>
      let t := parse n ys
      ⟨t.out.map (i :: ·),d.cost+t.cost+6⟩

theorem parse_iff (k : Nat) (w : Word) (xs : List Nat) :
    (parse k w).out = some xs ↔ xs.length = k ∧ w = bits xs := by
  induction k generalizing w xs with
  | zero => cases xs <;> cases w <;> simp [parse,bits]
  | succ k ih =>
    constructor
    · intro h
      rw [parse] at h
      split at h
      · contradiction
      · rename_i i ys e
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ts,j,rfl⟩ := h
        obtain ⟨l,rfl⟩ := (ih _ _).mp j
        exact ⟨congrArg Nat.succ l,digit_sound e⟩
    · rintro ⟨l,rfl⟩
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have u := (ih (bits xs) xs).mpr ⟨Nat.succ.inj l,rfl⟩
        simp only [bits,parse,digit_read,u,Option.map_some]

theorem parse_cost (k : Nat) (w : Word) :
    (parse k w).cost ≤ 5*w.length+6*k+3 := by
  induction k generalizing w with
  | zero => cases w <;> simp [parse]
  | succ k ih =>
    rw [parse]
    split
    · have := digit_cost w
      dsimp only
      omega
    · rename_i i ys e
      rw [digit_sound e]
      have := ih ys
      simp only [digit_paid,List.length_append,List.length_replicate,List.length_cons]
      omega

end ATL.Encoding.Listed.Certificate
