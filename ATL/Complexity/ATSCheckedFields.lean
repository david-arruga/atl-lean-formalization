import ATL.Complexity.ATSPromiseCount

/-! Testing variable-width records by prefix rescans. Only require the
boundary routine to be right when the preceding fields are valid.
A failed field cannot be hidden by arbitrary later scan results. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed
variable {A B : Type} (f : Field A)

def Accept (w : Word) := ∃ a r, w = f.bits a ++ r

theorem success (w : Word) : (f.run w).1.isSome = true ↔ Accept f w := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨a,r⟩,h⟩ => ⟨a,r,(f.exactRead ..).mp h⟩,
    fun ⟨a,r,h⟩ => ⟨(a,r),(f.exactRead ..).mpr h⟩⟩

def Many (n : Nat) (w : Word) := ∃ xs : List A, xs.length = n ∧ ∃ r, w = xs.flatMap f.bits ++ r

def Boundary (jump : Nat → Word → Word) :=
  ∀ (xs : List A) (r : Word), jump xs.length (xs.flatMap f.bits ++ r) = r

theorem every {jump : Nat → Word → Word} (h : Boundary f jump) (n : Nat) (w : Word) :
    Many f n w ↔ ∀ i : Fin n, Accept f (jump i.val w) := by
  constructor
  · rintro ⟨xs,rfl,r,rfl⟩ i
    have e : jump i.val (xs.flatMap f.bits ++ r) = (xs.drop i.val).flatMap f.bits ++ r := by
      have u := h (xs.take i.val) ((xs.drop i.val).flatMap f.bits ++ r)
      rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt i.isLt),← List.append_assoc,
        ← List.flatMap_append,List.take_append_drop] at u
      exact u
    rw [e,List.drop_eq_getElem_cons i.isLt,List.flatMap_cons,List.append_assoc]
    exact ⟨_,_,rfl⟩
  · induction n with
    | zero => exact fun _ => ⟨[],rfl,w,rfl⟩
    | succ n ih =>
      intro d
      obtain ⟨xs,l,r,e⟩ := ih (fun i => d i.castSucc)
      have a := d (Fin.last n)
      change Accept f (jump n w) at a
      rw [e,← l,h xs] at a
      obtain ⟨y,u,b⟩ := a
      exact ⟨xs ++ [y],by simp [l],u,by rw [e,b]; simp⟩

theorem list (w : Word) : Accept f.list w ↔
    (readHeader w).isSome = true ∧ Many f (Count.amount w) (Count.rest w) := by
  constructor
  · rintro ⟨xs,r,h⟩
    rw [Skip.form] at h
    have t := (readHeader_iff ..).mpr h
    obtain ⟨a,b⟩ := Count.fields t
    rw [a,b]
    exact ⟨Option.isSome_iff_exists.mpr ⟨_,t⟩,xs,rfl,r,rfl⟩
  · rintro ⟨t,xs,l,r,b⟩
    refine ⟨xs,r,?_⟩
    rw [Skip.form,l,← b,Count.split]
    exact (Count.complete w).mp t

theorem directory (n : Nat) (w : Word) :
    Accept (f.directory n) w ↔ Many f n w := by
  constructor
  · rintro ⟨g,r,h⟩
    exact ⟨(List.finRange n).map g,by simp,r,by rw [List.flatMap_map]; exact h⟩
  · rintro ⟨xs,l,r,h⟩
    refine ⟨Field.pack xs l,r,?_⟩
    rw [h]
    have t := congrArg (fun ys => List.flatMap f.bits ys) (Field.map_pack xs l)
    rw [List.flatMap_map] at t
    rw [← t]
    rfl

theorem pair (g : Field B) {next : Word → Word} (h : ∀ a r, next (f.bits a ++ r) = r)
    (w : Word) : Accept (f.pair g) w ↔ Accept f w ∧ Accept g (next w) := by
  constructor
  · rintro ⟨⟨a,b⟩,r,e⟩
    change w = f.bits a ++ g.bits b ++ r at e
    rw [e,List.append_assoc,h]
    exact ⟨⟨_,_,rfl⟩,_,_,rfl⟩
  · rintro ⟨⟨a,r,rfl⟩,t⟩
    rw [h] at t
    obtain ⟨b,v,rfl⟩ := t
    exact ⟨(a,b),v,(List.append_assoc ..).symm⟩

end ATL.Complexity.ATSPromise.Checked
