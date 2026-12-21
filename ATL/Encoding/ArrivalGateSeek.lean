import ATL.Encoding.ArrivalGateCheck

/-! Find the right blank by reading from position zero. At each backward
step a bit is latched, then written on the binary input stack. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat} (M : Machine n a)
variable (q : Fin n) (w : Word)

def seek (i : Nat) : System n a := ⟨.seek,atHead q w i,loaded []⟩

def copy (i : Nat) : System n a := ⟨.copy,atHead q w (i-1 : Int),loaded (w.drop i)⟩

theorem seekRun (i : Nat) (h : i ≤ w.length) :
    run M i (seek q w 0) = seek q w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add M i,ih (by omega)]
    simp only [seek,atHead,run,tick,Machine.initialTape_get w i h,Int.natCast_succ]

theorem turn :
    run M (w.length+1) (seek q w 0) = copy q w w.length := by
  rw [add M w.length,seekRun _ _ _ _ (by omega)]
  simp only [seek,atHead,run,tick,Machine.initialTape_blank w (w.length : Int) (Or.inr (by omega)),
    copy,List.drop_length]

theorem push (b : Bool) (v : Word) :
    let s := loaded v
    let t := s.work.input
    let r := replace s (Physical.move t ⟨Physical.scan t,.right⟩)
    replace r (Physical.move r.work.input ⟨some b,.stay⟩) = loaded (b::v) := by
  let t := Physical.place v
  let u := Physical.move t ⟨Physical.scan t,.right⟩
  change replace (replace (loaded v) u) (Physical.move u ⟨some b,.stay⟩) = _
  have g : Physical.move u ⟨some b,.stay⟩ = Physical.place (b::v) := Physical.push b v
  rw [g]
  rfl

end ATL.Encoding.Listed.Forward.Gate
