import ATL.Complexity.ImplicitScanPath

/-! A forest of zero outstanding guards allows any remaining word. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

variable {k : Nat}

inductive Token (k : Nat) : Word → Nat → Word → Prop
  | top (r : Word) : Token k (false::false::false::r) 0 r
  | atom (i : Fin k) (v : Nat) (r : Word) :
      Token k (false::false::true::putIndex i (putHeader v r)) 0 r
  | neg (r : Word) : Token k (false::true::false::r) 1 r
  | conj (r : Word) : Token k (false::true::true::r) 2 r
  | disj (r : Word) : Token k (true::false::false::r) 2 r

theorem Token.short {w r : Word} {d : Nat} (h : Token k w d r) : r.length < w.length := by
  cases h <;> simp [putIndex_length,putHeader_length] <;> omega

inductive Forest (k : Nat) : Nat → Word → Prop
  | nil (r : Word) : Forest k 0 r
  | cons {r : Word} {n : Nat} (f : Guard k) (t : Forest k n r) :
      Forest k (n+1) (Wire.put f r)

theorem single (w : Word) : Forest k 1 w ↔ ATSPromise.Checked.Accept (Wire.field k) w := by
  constructor
  · intro h
    cases h with
    | @cons r n f t =>
      exact ⟨f,r,by change Wire.put f _ = Wire.put f [] ++ _; rw [← Wire.append,List.nil_append]⟩
  · rintro ⟨f,r,e⟩
    change w = Wire.put f [] ++ r at e
    rw [← Wire.append,List.nil_append] at e
    rw [e]
    exact .cons f (.nil r)

theorem peel {w : Word} {n : Nat} (h : Forest k (n+1) w) :
    ∃ d r, Token k w d r ∧ Forest k (n+d) r := by
  cases h with
  | cons f t =>
    cases f with
    | top => exact ⟨_,_,.top _,t⟩
    | atom i v => exact ⟨_,_,.atom i v _,t⟩
    | neg f => exact ⟨_,_,.neg _,.cons f t⟩
    | conj f g => exact ⟨_,_,.conj _,.cons f (.cons g t)⟩
    | disj f g => exact ⟨_,_,.disj _,.cons f (.cons g t)⟩

theorem rebuild {w r : Word} {d n : Nat} (h : Token k w d r)
    (t : Forest k (n+d) r) : Forest k (n+1) w := by
  cases h with
  | top => exact .cons .top t
  | atom i v => exact .cons (.atom i v) t
  | neg => cases t with | cons f u => exact .cons (.neg f) u
  | conj =>
    cases t with
    | cons f u => cases u with | cons g v => exact .cons (.conj f g) v
  | disj =>
    cases t with
    | cons f u => cases u with | cons g v => exact .cons (.disj f g) v

end ATL.Complexity.Implicit.Reader
