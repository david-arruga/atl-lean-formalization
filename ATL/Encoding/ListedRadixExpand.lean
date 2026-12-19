import ATL.Encoding.ListedProfileEmit

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

/-- Start with the highest action. Prepending its block before processing
the next smaller action leaves the finished product in ascending order. -/
def down (us : List Path.Spine) : Nat → List Path.Spine × Nat → (List Path.Spine × Nat) × Nat
  | 0, acc => (acc,0)
  | n+1, acc =>
    let r := down us n (Path.prepend n us acc)
    (r.1,r.2+1)

def blocks (us : List Path.Spine) (n : Nat) :=
  (List.finRange n).flatMap fun a => us.map (List.cons a.val)

theorem blocks_succ (us : List Path.Spine) (n : Nat) :
    blocks us (n+1) = blocks us n ++ us.map (List.cons n) := by
  simp [blocks,List.finRange_succ_last,List.flatMap_map]

theorem down_eq (us : List Path.Spine) (n : Nat) (acc : List Path.Spine × Nat) :
    down us n acc = ((blocks us n ++ acc.1,acc.2+(blocks us n).length),n) := by
  induction n generalizing acc with
  | zero => simp [down,blocks]
  | succ n ih =>
    rw [down,ih,Path.prepend_eq,blocks_succ]
    simp only [List.append_assoc,List.length_append,List.length_map]
    simp only [Prod.mk.injEq,true_and,and_true]; omega

theorem down_expand (us : List Path.Spine) (n : Nat) :
    down us n ([],0) = (Path.expand us (List.finRange n),n) := by
  rw [down_eq,Path.expand_eq]
  simp [blocks]

/-- Count emitted header bits without an intermediate concatenation. -/
def header : Nat → Word → Word × Nat
  | 0, w => (false :: w,1)
  | n+1, w =>
    let t := header n w
    (true :: t.1,t.2+1)

theorem header_eq (n : Nat) (w : Word) : header n w = (putHeader n w,n+1) := by
  induction n <;> simp [header,putHeader, *]

theorem header_append (n : Nat) (w : Word) :
    (header n w).1 = putHeader n [] ++ w := by
  rw [header_eq,← putHeader_append,List.nil_append]

end ATL.Encoding.Listed.Wire.Pull.Radix
