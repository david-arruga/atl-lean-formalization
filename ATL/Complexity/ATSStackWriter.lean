import ATL.Complexity.ATSStackListing
import ATL.Complexity.Transducer

/-! A reader-to-writer adapter. Copy the marked binary input to the
work tape and rewind. Run an ordinary machine without emitting, then
scan for output from its final head position until the first absent
bit. Correctness requires a nonnegative simulated head and a terminated
output segment, established separately for the stack compiler. -/
namespace ATL.Complexity.ATSStack.Writer
open Listing

inductive Phase (n : Nat) where
  | load
  | rewind
  | sim (q : Fin n)
  | send
  | stop

instance (n : Nat) : Listing (Phase n) where
  data := [.load,.rewind,.send,.stop] ++ (List.finRange n).map Phase.sim
  mem x := by cases x <;> simp [List.mem_finRange]

variable {n a : Nat} (M : Machine n a) (readout : Symbol a → Option Bool)

abbrev Count (n : Nat) := size (Phase n)
noncomputable section

def go (p : Phase n) (source : Motion) (y : Symbol a) (move : Motion)
    (out : Option Bool := none) : Command (Count n) a :=
  ⟨code p,source,y,move,out⟩

def halted : Phase n → Bool
  | .stop => true
  | _ => false

def micro (p : Phase n) (x : InputSymbol) (y : Symbol a) : Command (Count n) a :=
  match p with
  | .load =>
    match x with
    | .left => go .load .right y .stay
    | .bit b => go .load .right (.input b) .right
    | .right => go .rewind .stay y .stay
  | .rewind =>
    match x with
    | .left => go (.sim M.start) .stay y .stay
    | _ => go .rewind .left y .left
  | .sim q =>
    match M.answer q with
    | some _ => go .send .stay y .stay
    | none =>
      let c := M.transition q y
      go (.sim c.target) .stay c.write c.move
  | .send =>
    match readout y with
    | none => go .stop .stay y .stay
    | some b => go .send .stay y .right (some b)
  | .stop => go .stop .stay y .stay

def writer : Transducer (Count n) a where
  start := code (Phase.load (n := n))
  halt q := halted (read q)
  transition q := micro M readout (read q)

end

/-- An exact snapshot of the physical transducer, including output. -/
structure At (w : List Bool) (t : Nat) (p : Phase n) (i : Transducer.Position w)
    (h : Nat) (s : Nat → Symbol a) (z : List Bool) : Prop where
  control : ((writer M readout).run w t).control = code p
  input : ((writer M readout).run w t).input = i
  head : ((writer M readout).run w t).head = h
  tape : ((writer M readout).run w t).tape = s
  output : (writer M readout).output w t = z

variable {M readout} {w : List Bool} {t : Nat} {p : Phase n}
    {i : Transducer.Position w} {h : Nat} {s : Nat → Symbol a} {z : List Bool}

theorem At.status (a : At M readout w t p i h s z) :
    (writer M readout).Halted w t ↔ halted p = true := by
  rw [Transducer.Halted,a.control]
  change halted (read (code p)) = _ ↔ _
  rw [read_code]

theorem At.advance (a : At M readout w t p i h s z) (live : halted p = false)
    (q : Phase n) (m : Motion) (y : Symbol _) (u : Motion) (b : Option Bool)
    (ins : micro M readout p (Transducer.read w i) (s h) = go q m y u b) :
    At M readout w (t+1) q (Transducer.shift i m) (Transducer.move h u)
      (fun j => if j = h then y else s j) (z ++ b.toList) := by
  have eq : (writer M readout).run w t = ⟨code p,i,h,s⟩ := by
    conv => rhs; rw [← a.control,← a.input,← a.head,← a.tape]
  constructor <;> simp only [Transducer.run,Transducer.output,eq,a.output] <;>
   simp only [
    Transducer.tick,writer,read_code,live,Bool.false_eq_true,if_false,ins,go]

theorem At.same (a : At M readout w t p i h s z) (live : halted p = false)
    (q : Phase n) (m u : Motion)
    (ins : micro M readout p (Transducer.read w i) (s h) = go q m (s h) u) :
    At M readout w (t+1) q (Transducer.shift i m) (Transducer.move h u) s z := by
  have e : (fun j => if j = h then s h else s j) = s := by
    funext j
    split <;> simp_all only
  simpa only [e,Option.toList_none,List.append_nil] using
    a.advance live q m _ u none ins

end ATL.Complexity.ATSStack.Writer
