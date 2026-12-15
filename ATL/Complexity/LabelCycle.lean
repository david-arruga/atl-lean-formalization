import ATL.Complexity.LabelShuttle

/-! A successful round consumes exactly one unit of the field and
advances one data cell. Underflow stays at the selected bit. -/
namespace ATL.Complexity.LabelCycle
open Encoding AtomRegister LabelControl LabelShuttle RegionTape DecisionLink TickPath
  LabelBorrow Decrement

def time (i k : Int) (n : Nat) := 2*(k-i).toNat+2*n+3

variable (s : Tape 21) (i k : Int) (os bs : Word)

theorem installed (b : Bool) (atBit : s i = .input b) (lt : i < k) :
    write (field s k os bs) i (.input b) = field s k os bs := by
  have e := (AtomRegister.outside s k os bs i (by omega)).trans atBit
  funext j
  by_cases a : j = i <;> simp [RegionTape.write,a,e]

theorem round (eq : os.length = bs.length) (lt : i < k) (clear : gap s i k)
    (start : s k = fence) (stop : unpack (s (k+os.length+1)) = none)
    (atBit : ∃ b, s i = .input b) :
    let more := !(borrow bs)
    Path machine ⟨0,i,field s k os bs⟩
      (time i k os.length + if more then 0 else 2*os.length+2)
      ⟨if more then 0 else 7,if more then i+1 else i,
        field s k os (if more then predBits bs else os)⟩ := by
  obtain ⟨b,e⟩ := atBit
  let v := write s i (pin b)
  have st : v k = fence := by simp [v,RegionTape.write,show k ≠ i by omega,start]
  have en : unpack (v (k+os.length+1)) = none := by
    simp [v,RegionTape.write,show k+os.length+1 ≠ i by omega,stop]
  have same (ys : Word) (j : Int) (h : j ≤ k) :
      field s k os ys j = s j := AtomRegister.outside _ _ _ _ _ (.inl h)
  have freeGap (ys : Word) : gap (field s k os ys) i k := by
    intro j a h
    rw [same _ _ (by omega)]
    exact clear j a h
  have a := out (field s k os bs) i k b lt (freeGap _) ((same _ _ (by omega)).trans start)
  rw [installed s i k os bs b e lt,AtomRegister.commute s k os bs i _ (by omega)] at a
  have h := join (join a (scan v k os bs eq en)) (debit v k os bs eq)
  have finish (ys : Word) (more : Bool) :=
    back (field s k os ys) i k b lt (freeGap _) ((same _ _ (by omega)).trans start) more
  cases g : borrow bs with
  | false =>
    rw [g] at h
    have z := finish (predBits bs) true
    rw [installed s i k _ _ b e lt,AtomRegister.commute s k os _ i _ (by omega)] at z
    simp only [time,Bool.not_false,if_true]
    rw [show 2*(k-i).toNat+2*os.length+3+0 =
      (k-i).toNat+1+(os.length+1)+os.length+((k-i).toNat+1) by omega]
    have r := join h z; exact r
  | true =>
    rw [g] at h
    have c := LabelRestore.reset v k os (predBits bs) (by simpa using eq) st en
    have z := finish os false
    rw [installed s i k _ _ b e lt,AtomRegister.commute s k os _ i _ (by omega)] at z
    simp only [time,Bool.not_true, Bool.false_eq_true,if_false]
    rw [show 2*(k-i).toNat+2*os.length+3+(2*os.length+2) =
      (k-i).toNat+1+(os.length+1)+os.length+(2*os.length+2)+((k-i).toNat+1) by omega]
    have r := join (join h c) z; exact r

end ATL.Complexity.LabelCycle
