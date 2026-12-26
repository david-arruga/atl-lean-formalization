import ATL.Complexity.ATSClauseLookup

/-! MC-011. A literal consists of any finite bit string and a sign.
Encode each name bit b by 1b and terminate with 0 followed by the
sign. In particular a leading zero and the empty name are significant.
A clause is an ordered triple, with no distinctness promise. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding Guarded

abbrev Lit := Word × Bool
abbrev Triple := Fin 3 → Lit
abbrev Form := List Triple

def three (a b c : Lit) : Triple := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else c

theorem three_eta (c : Triple) : three (c 0) (c 1) (c 2) = c := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

def signs (s : Bool) : Word → Word
  | [] => [false,s]
  | b :: w => true :: b :: signs s w

def literal (a : Lit) := signs a.2 a.1

theorem signs_length (s : Bool) (x : Word) : (signs s x).length = 2*(x.length+1) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [signs,List.length_cons,ih]; omega

theorem lit_length (a : Lit) : (literal a).length = 2*(a.1.length+1) :=
  signs_length _ _

abbrev Read (α : Type) := Bill (Option (α × Word))

def getLit : Word → Read Lit
  | [] => ⟨none,2⟩
  | [_] => ⟨none,3⟩
  | false :: s :: w => ⟨some (([],s),w),5⟩
  | true :: b :: w =>
    let r := getLit w
    ⟨r.out.map (fun p => ((b :: p.1.1,p.1.2),p.2)),r.cost+7⟩

theorem getLit_read (a : Lit) (r : Word) :
    (getLit (literal a ++ r)).out = some (a,r) := by
  obtain ⟨w,s⟩ := a
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [literal,signs,List.cons_append,getLit] at *
    rw [ih]
    rfl

theorem getLit_sound {w : Word} {a : Lit} {r : Word}
    (h : (getLit w).out = some (a,r)) : w = literal a ++ r := by
  match w with
  | [] => contradiction
  | [_] => contradiction
  | false :: s :: t => cases h; rfl
  | true :: b :: t =>
    simp only [getLit,Option.map_eq_some_iff] at h
    obtain ⟨⟨⟨v,s⟩,u⟩,j,e⟩ := h
    cases e
    rw [getLit_sound j]
    rfl

theorem getLit_iff (w : Word) (a : Lit) (r : Word) :
    (getLit w).out = some (a,r) ↔ w = literal a ++ r :=
  ⟨getLit_sound,fun h => h.symm ▸ getLit_read a r⟩

theorem getLit_cost (w : Word) : (getLit w).cost ≤ 4*w.length+2 := by
  match w with
  | [] => exact Nat.le_refl _
  | [_] => simp only [getLit,List.length_cons,List.length_nil]; omega
  | false :: _ :: t => simp only [getLit,List.length_cons]; omega
  | true :: _ :: t =>
    have := getLit_cost t
    simp only [getLit,List.length_cons]
    omega

theorem getLit_paid (a : Lit) (r : Word) :
    (getLit (literal a ++ r)).cost = 7*a.1.length+5 := by
  obtain ⟨w,s⟩ := a
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [literal,signs,List.cons_append,getLit,List.length_cons] at *
    omega

def rowBits (c : Triple) := literal (c 0) ++ (literal (c 1) ++ literal (c 2))

def getRow (w : Word) : Read Triple :=
  let u := getLit w
  match u.out with
  | none => ⟨none,u.cost+2⟩
  | some (a,x) =>
    let v := getLit x
    match v.out with
    | none => ⟨none,u.cost+v.cost+4⟩
    | some (b,y) =>
      let t := getLit y
      ⟨t.out.map (fun p => (three a b p.1,p.2)),u.cost+v.cost+t.cost+8⟩

theorem getRow_read (c : Triple) (r : Word) :
    (getRow (rowBits c ++ r)).out = some (c,r) := by
  simp only [rowBits,List.append_assoc,getRow,getLit_read,Option.map_some,three_eta]

theorem getRow_sound {w : Word} {c : Triple} {r : Word}
    (h : (getRow w).out = some (c,r)) : w = rowBits c ++ r := by
  unfold getRow at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i a x e
    split at h
    · contradiction
    · rename_i b y f
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨d,u⟩,j,eq⟩ := h
      cases eq
      rw [getLit_sound e,getLit_sound f,getLit_sound j,rowBits,List.append_assoc,List.append_assoc]
      rfl

theorem row_length (c : Triple) : (rowBits c).length =
    2*((c 0).1.length+(c 1).1.length+(c 2).1.length+3) := by
  simp only [rowBits,List.length_append,lit_length]
  omega

theorem getRow_paid (c : Triple) (r : Word) :
    (getRow (rowBits c ++ r)).cost ≤ 4*(rowBits c).length := by
  rw [row_length]
  simp only [rowBits,List.append_assoc,getRow,getLit_read,getLit_paid]
  omega

theorem getRow_cost (w : Word) : (getRow w).cost ≤ 4*w.length+10 := by
  simp only [getRow]
  split
  · have := getLit_cost w
    dsimp only; omega
  · rename_i a x e
    rw [getLit_sound e,getLit_paid,List.length_append,lit_length]
    split
    · have := getLit_cost x
      dsimp only; omega
    · rename_i b y f
      rw [getLit_sound f,getLit_paid,List.length_append,lit_length]
      have := getLit_cost y
      dsimp only; omega

end ATL.Complexity.ATSClauses.Binary
