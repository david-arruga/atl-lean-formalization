import ATL.Complexity.SATDigitCompare

/-! Restoring threshold and equality queries for any valid player. -/
namespace ATL.Complexity.SATDigitQuery
open SATProfileStrip SATDigitLayout SATDigitAddress TrackProduct DecisionLink DecisionSeq

abbrev Test := Σ q, Machine q SATDigitLayout.width
def Runs (M : Test) (s : Tape SATDigitLayout.width) (b : Bool) (C : Nat) :=
  ∃ t ≤ C, Call M.2 0 s t b 0 s
def aux {q : Nat} (M : Machine q E) := lift (plain 1 E) M
def walk (dir : Motion) := aux (scratch (SATDigitPointer.scan dir))
def reset := follow (walk .left) (aux (scratch SATProfileErase.machine))
def testData (exactly : Bool) := lift dataView (SATDigitCompare.machine exactly)
def query (exactly : Bool) (ops : List Bool) : Test :=
  ⟨_,follow (aux (build ops)) (follow (walk .right)
    (BooleanLink.machine (fun y _ => y) (testData exactly) reset))⟩
def cost (w a m j : Nat) (ops : List Bool) :=
  clock w a m j ops + 4*(SATProfileAddress.addr [] w a + offset m j ops)+9

theorem call (ds : List Nat) (w a m j d : Nat) (ok : ∀ u ∈ ds, u ≤ w)
    (hit : ds[a]? = some d) (exactly : Bool) (ops : List Bool) (le : offset m j ops ≤ w) :
    Runs (query exactly ops) (board ds w a m j [])
      (SATDigitCompare.result exactly d (offset m j ops)) (cost w a m j ops) := by
  let data := frame [] [] w ds
  obtain ⟨_,ht,u,dense,len,p⟩ := SATDigitAddress.call w a m j ops
  have q := onScratch w a m j (SATDigitPointer.seek u dense)
  have r := onScratch w a m j (SATDigitPointer.back u dense)
  have z := onScratch w a m j (SATDigitPointer.erase u dense)
  have probe := SATDigitCompare.call ds w a d ok hit _ le exactly
  rw [← len] at probe
  have path := pass (TrackProduct.call (plain 1 E) data p)
    (pass (TrackProduct.call (plain 1 E) data q)
      (BooleanLink.call (fun y _ => y) (TrackProduct.call dataView (args w a m j u) probe)
        (pass (TrackProduct.call (plain 1 E) data r) (TrackProduct.call (plain 1 E) data z))))
  exact ⟨_,by unfold cost; omega,path⟩

end ATL.Complexity.SATDigitQuery
