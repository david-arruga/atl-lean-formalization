import ATL.Complexity.SparseLength

/-! A one-variable formula may use any natural number as the name.
Distinguish at most one distinct name from exactly one. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena ATSPromise
variable {k : Nat} {B : Type}

def uses (a : B) : Expr (Fin k) B → Prop
  | .atom b => a = b
  | .bot => False
  | .imp f g | .until _ f g => uses a f ∨ uses a g
  | .next _ f | .always _ f => uses a f

def oneName (strict : Bool) (f : Expr (Fin k) B) : Prop :=
  (∀ a b, uses a f → uses b f → a = b) ∧ (strict = true → ∃ a, uses a f)

def single (strict : Bool) (pos : 0 < k) (w : Word) : Prop :=
  ∃ f : Expr (Fin k) Nat, w = inputWord f ∧ oneName strict f ∧ Satisfiable pos f

theorem usesBit (a : Nat) (f : Expr (Fin k) Nat) :
    true :: bits a ∈ tokens (rename bits f) ↔ uses a f := by
  have eq (b : Nat) : bits a = bits b ↔ a = b :=
    ⟨fun h => by simpa only [number_bits] using congrArg number h,congrArg bits⟩
  induction f <;> simp [tokens,rename,uses, *]

def named (u : Word) := u.head?.getD false = true

theorem identify {v : Word} (h : named v) : v = true :: bits (number v.tail) := by
  cases v with
  | nil => contradiction
  | cons c v => simp [named] at h; simp [h,bits_number]

def present (xs : List Word) (v : Word) := v ∈ xs ∧ named v

def acceptable (strict : Bool) (xs : List Word) : Prop :=
  (∀ u v, present xs u → present xs v → u = v) ∧
  (strict = true → ∃ u, present xs u)

theorem found (f : Expr (Fin k) Nat) (v : Word) :
    present (records (Count.rest (inputWord f))) v ↔
      ∃ a, uses a f ∧ v = true :: bits a := by
  have a : Count.rest (inputWord f) = packets (tokens (rename bits f)) :=
    (Count.fields (readHeader_putHeader ..)).2
  rw [a,complete]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨number v.tail,?_,identify h⟩
    rw [← usesBit,← identify h]
    exact (List.mem_append.mp m).resolve_right (by
      rw [identify h]; simp)
  · rintro ⟨b,h,rfl⟩
    exact ⟨List.mem_append_left _ ((usesBit b f).mpr h),rfl⟩

theorem policy (strict : Bool) (f : Expr (Fin k) Nat) :
    acceptable strict (records (Count.rest (inputWord f))) ↔ oneName strict f := by
  simp only [acceptable,found,oneName]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨fun a b i j => ?_,fun t => ?_⟩
    · have e := u _ _ ⟨a,i,rfl⟩ ⟨b,j,rfl⟩
      simpa only [List.tail_cons,number_bits] using congrArg (fun w => number w.tail) e
    · obtain ⟨_,a,i,_⟩ := h t
      exact ⟨a,i⟩
  · rintro ⟨u,h⟩
    constructor
    · rintro _ _ ⟨a,i,rfl⟩ ⟨b,j,rfl⟩
      rw [u a b i j]
    · intro t
      obtain ⟨a,i⟩ := h t
      exact ⟨_,a,i,rfl⟩

end ATL.Complexity.Sparse
