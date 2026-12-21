import ATL.Encoding.ArrivalLocalHalt
import ATL.Complexity.IndexOrder

/-! A serial big-endian to unary converter. One input tape is a
concatenation of equal-width fields, with the width on a separate
unary tape. The output has a terminator after every unary numeral. -/
namespace ATL.Encoding.Listed.Relation.VM.Numeral
open Forward Stack

inductive PC where
  | next | read | twice (b : Bool) | second (b : Bool) | move (b : Bool)
  | emit | rewind | flip | done
  deriving Repr, DecidableEq

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .next => (if h.right.isSome then .read else .flip,idle)
  | .read =>
    if h.width.isSome then
      (.twice (h.right.getD false),{idle with width := .pop,spent := .push true,right := .pop})
    else (.emit,idle)
  | .twice b =>
    if h.bits.isSome then (.second b,{idle with bits := .pop,action := .push true})
    else (.move b,idle)
  | .second b => (.twice b,{idle with action := .push true})
  | .move b =>
    if h.action.isSome then (p,{idle with action := .pop,bits := .push true})
    else (.read,if b then {idle with bits := .push true} else idle)
  | .emit =>
    if h.bits.isSome then (p,{idle with bits := .pop,out := .push true})
    else (.rewind,{idle with out := .push false})
  | .rewind =>
    if h.spent.isSome then (p,{idle with spent := .pop,width := .push true}) else (.next,idle)
  | .flip => match h.out with
    | some b => (p,{idle with out := .pop,left := .push b})
    | none => (.done,idle)
  | .done => (p,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def st (p : PC) (w : Word) (d u n a : Nat) (o l : Word) : Local.State PC :=
  ⟨p,{uniform [] with
    right := w, width := unary d, spent := unary u, bits := unary n
    action := unary a, out := o, left := l}⟩

variable (b : Bool) (w : Word) (d u n a : Nat) (o : Word)

theorem twice :
    Local.run prog (2*n+1) (st (.twice b) w d u n a o []) =
      st (.move b) w d u 0 (a+2*n) o [] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,show a+2*(n+1) = a+2+2*n by omega]
    exact ih (a+2)

theorem move :
    Local.run prog (a+1) (st (.move b) w d u n a o []) =
      st .read w d u (n+a+b.toNat) 0 o [] := by
  induction a generalizing n with
  | zero => cases b <;> rfl
  | succ a ih =>
    rw [show n+a.succ = n+1+a by omega]
    exact ih (n+1)

theorem digit :
    Local.run prog (4*n+3) (st .read (b::w) (d+1) u n 0 o []) =
      st .read w d (u+1) (2*n+b.toNat) 0 o [] := by
  rw [show 4*n+3 = ((2*n+1)+(2*n+1))+1 by omega,Local.run,Local.add]
  change Local.run prog _ (Local.run prog _ (st (.twice b) w d (u+1) n 0 o [])) = _
  rw [twice,Nat.zero_add,move,Nat.zero_add]

def price : Word → Nat → Nat
  | [],_ => 0
  | b::w,n => (4*n+3) + price w (2*n+b.toNat)

def val (w : Word) (n : Nat) := w.foldl (fun a b => 2*a+b.toNat) n

theorem field (v : Word) :
    Local.run prog (price v n) (st .read (v++w) v.length u n 0 o []) =
      st .read w 0 (u+v.length) (val v n) 0 o [] := by
  induction v generalizing u n with
  | nil => rfl
  | cons c v ih =>
    rw [price,Local.add,List.cons_append,List.length_cons,digit,ih,
      show u+v.length.succ = u+1+v.length by omega]
    rfl

theorem charge (v : Word) :
    price v n + 4*n ≤ 4*val v n + 3*v.length := by
  induction v generalizing n with
  | nil => simp [price,val]
  | cons c v ih =>
    have g := ih (2*n+c.toNat)
    rw [price,List.length_cons,show val (c::v) n = val v (2*n+c.toNat) from rfl]
    omega

end ATL.Encoding.Listed.Relation.VM.Numeral
