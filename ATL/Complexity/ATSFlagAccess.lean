import ATL.Complexity.ATSFlagDrop
import ATL.Complexity.ATSFlagScanLength

/-! A sequence of independent packets with a zero after each one.
One pass counts packets or reads one packet at a unary offset. -/
namespace ATL.Complexity.ATSRetained.Family.Access
open Encoding ATSStack ATSPrintIndex ATSFlagScan

inductive Q | tag | payload | done
instance : Listing Q where
  data := [.tag,.payload,.done]
  mem i := by cases i <;> simp

inductive K | src | offset | out
instance : Listing K where
  data := [.src,.offset,.out]
  mem i := by cases i <;> simp

def act (q : Q) (i o : Op Bool) : Q × Edits K Bool :=
  (q,fun | .src => .pop | .offset => i | .out => o)

def machine (count : Bool) : Program Q K Bool where
  start := .tag
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .tag => match c .src with
      | none => act .done .stay .stay
      | some true => act .payload .stay .stay
      | some false =>
        if count then act .tag .stay (.push true)
        else if (c .offset).isSome then act .tag .pop .stay
        else act .done .stay .stay
    | .payload =>
      act .tag .stay (if count || (c .offset).isSome then .stay else Loop.push (c .src))
    | .done => act .done .stay .stay

def pos (q : Q) (x : Word) (i : Nat) (r : Word) : State Q K Bool :=
  ⟨q,fun | .src => x | .offset => unary i | .out => r⟩

def sequence {A : Type} (code : A → Word) (xs : List A) :=
  xs.flatMap fun a => flags (code a)

theorem skip (b : Bool) (i : Nat) (h : b = true ∨ 0 < i) (x s r : Word) :
    (machine b).Path (pos .tag (flags x ++ s) i r) (flags x).length
      (pos .tag s (if b then i else i-1) (if b then true :: r else r)) := by
  induction x with
  | nil =>
    apply Program.Path.step
    cases b <;> cases i <;> first | simp at h | skip
    all_goals exact congrArg (State.mk Q.tag) (by funext k; cases k <;> rfl)
  | cons a x ih =>
    have u : (machine b).Path (pos .tag (flags (a::x) ++ s) i r) 1
        (pos .payload (a :: (flags x ++ s)) i r) := by
      exact .step (congrArg (State.mk Q.payload) (by funext k; cases k <;> rfl))
    have v : (machine b).Path (pos .payload (a :: (flags x ++ s)) i r) 1
        (pos .tag (flags x ++ s) i r) := by
      apply Program.Path.step
      cases b <;> cases i <;> simp at h
      all_goals exact congrArg (State.mk Q.tag) (by funext k; cases k <;> rfl)
    exact ((u.trans v).trans ih).mono (by rw [flags_length,flags_length,List.length_cons]; omega)

theorem take (x s r : Word) :
    (machine false).Path (pos .tag (flags x ++ s) 0 r) (flags x).length
      (pos .done s 0 (x.reverse ++ r)) := by
  induction x generalizing r with
  | nil => exact .step (congrArg (State.mk Q.done) (by funext k; cases k <;> rfl))
  | cons a x ih =>
    have u : (machine false).Path (pos .tag (flags (a::x) ++ s) 0 r) 1
        (pos .payload (a :: (flags x ++ s)) 0 r) :=
      .step (congrArg (State.mk Q.payload) (by funext k; cases k <;> rfl))
    have v : (machine false).Path (pos .payload (a :: (flags x ++ s)) 0 r) 1
        (pos .tag (flags x ++ s) 0 (a::r)) :=
      .step (congrArg (State.mk Q.tag) (by funext k; cases k <;> rfl))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((u.trans v).trans (ih _)).mono (by rw [flags_length,flags_length,List.length_cons]; omega)

end ATL.Complexity.ATSRetained.Family.Access
