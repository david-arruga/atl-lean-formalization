import ATL.Encoding.GuardedWire
import ATL.Encoding.ListedWire

/-! Binary syntax for MC-010. Guard constants have unary codes and
need not be legal actions. In particular a failed comparison with a
large index is different from a malformed word. -/
namespace ATL.Complexity.Implicit.Wire
open Encoding Guarded Listed
variable {k : Nat}

def put : Guard k → Word → Word
  | .top, r => false::false::false::r
  | .atom i v,r => false::false::true::putIndex i (putHeader v r)
  | .neg f,r => false::true::false::put f r
  | .conj f g,r => false::true::true::put f (put g r)
  | .disj f g,r => true::false::false::put f (put g r)

theorem append (g : Guard k) (w r : Word) : put g (w ++ r) = put g w ++ r := by
  induction g generalizing w <;> simp only [put,putIndex_append,putHeader_append,List.cons_append, *]

def extra : Guard k → Nat
  | .top => 0
  | .atom _ v => indexWidth k + v + 1
  | .neg f => extra f
  | .conj f g | .disj f g => extra f + extra g

theorem length (g : Guard k) (w : Word) :
    (put g w).length = 3*g.size + extra g + w.length := by
  induction g generalizing w <;>
    simp only [put,extra,Guard.size,List.length_cons,putIndex_length,putHeader_length, *] <;> omega

theorem positive (g : Guard k) : 0 < g.size := by cases g <;> simp [Guard.size]

def scan (k : Nat) : Nat → Word → Option (Guard k × Word)
  | 0,_ => none
  | n+1,w =>
    match w with
    | false::false::false::r => some (.top,r)
    | false::false::true::r => do
      let (i,u) ← readIndex k r
      let (v,t) ← readHeader u
      some (.atom i v,t)
    | false::true::false::r => do
      let (f,t) ← scan k n r
      some (.neg f,t)
    | false::true::true::r => do
      let (f,u) ← scan k n r
      let (g,t) ← scan k n u
      some (.conj f g,t)
    | true::false::false::r => do
      let (f,u) ← scan k n r
      let (g,t) ← scan k n u
      some (.disj f g,t)
    | _ => none

theorem consume (g : Guard k) (r : Word) (n : Nat) (h : g.size ≤ n) :
    scan k n (put g r) = some (g,r) := by
  induction g generalizing r n with
  | top | atom _ _ =>
    cases n with
    | zero => simp [Guard.size] at h
    | succ n => simp [scan,put,readIndex_putIndex,readHeader_putHeader]
  | neg g ih =>
    simp only [Guard.size] at h
    cases n with
    | zero => omega
    | succ n => simp [scan,put,ih r n (by omega)]
  | conj f g ih jh | disj f g ih jh =>
    simp only [Guard.size] at h
    cases n with
    | zero => omega
    | succ n => simp [scan,put,ih _ n (by omega),jh r n (by omega)]

end ATL.Complexity.Implicit.Wire
