import ATL.Complexity.ATSRetainedStream
import ATL.Complexity.ATSPrintRows
import ATL.Complexity.ATSPrintWidth

/-! Recover both dimensions from a nonempty stream. The row used
as a witness is chosen by the execution of the first program. No
index, row boundary or dimension is an input to either program. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape

def readTable (i : ATSPrintRows.Track) : Option Unit :=
  if i = .src then some () else none

def readRow (i : ATSPrintWidth.Pin) : Option ATSPrintRows.Track :=
  if i = .src then some .row else none

def meter (seq : Bool) :=
  ATSPrintRows.program.join (ATSPrintWidth.program seq) (fun _ => true) readRow

def inlet := Program.mirror readRow none readTable

def outlet : Gauge → Option (ATSPrintRows.Track ⊕ ATSPrintWidth.Pin)
  | .count => some (.inl .count)
  | .width => some (.inr .width)
  | .pred => some (.inr .pred)

theorem meterPath (seq : Bool) {k N : Nat}
    (f : Fin N → Listed.Row k (if seq then 2 else 1) N) (pos : 0 < N) :
    ∃ z, (meter seq).Path ((meter seq).enter inlet (fun _ => tableInput f))
      (21*((tableInput f).length+1)) z ∧ (meter seq).answer z.control = some true ∧
      Program.route outlet [] z.stacks = measures k N := by
  let P := ATSPrintRows.program
  let D := ATSPrintWidth.program seq
  obtain ⟨y,x,a,ok,c,r⟩ := ATSPrintRows.path f pos
  obtain ⟨u,b,yes,w,v⟩ := ATSPrintWidth.path seq (f x)
  have e : P.enter readTable (fun _ => tableInput f) =
      ⟨P.start,ATSPrintRows.initial (tableInput f)⟩ := by
    unfold Program.enter
    congr 1
    funext i
    cases i <;> rfl
  have g : D.enter readRow y.stacks =
      ⟨D.start,ATSPrintWidth.initial (rowInput (f x)).reverse⟩ := by
    unfold Program.enter
    congr 1
    funext i
    cases i with
    | src => exact r
    | _ => rfl
  have front := P.enter_before readTable _ D (fun _ => true) readRow _ e
  have last : D.Path (D.enter readRow y.stacks) (10*((rowInput (f x)).length+1)) u := by
    rw [g]
    exact b
  refine ⟨Program.after ATSPrintRows.Control y.stacks u,?_,yes,?_⟩
  · unfold meter inlet
    rw [front]
    have l := ATSPrintRows.row_le f x
    exact (P.join_continue D (fun _ => true) readRow a ok rfl last).mono (by omega)
  · funext i
    cases i with
    | count => exact c
    | width => exact w
    | pred => exact v

theorem meterCost {u N e : Nat} (h : u ≤ (N+2)^e) :
    21*(u+1) ≤ (N+2)^(e+6) := by
  have a := Nat.pow_pos (n:=e) (show 0 < N+2 by omega)
  have b := Nat.mul_le_mul_left ((N+2)^e)
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 6)
  rw [Nat.pow_add (N+2) e]
  omega

end ATL.Complexity.ATSRetained
