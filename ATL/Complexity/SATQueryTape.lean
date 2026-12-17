import ATL.Complexity.SATPacked

/-! A query uses the two address pins below the descriptor and mask
tracks. Both upper tracks are preserved throughout each comparison. -/
namespace ATL.Complexity.SATQueryTape
open Encoding SATPins SATTracks SATCanvas DecisionLink SATVirtual SATReadRows

abbrev Proc := Σ n, Machine n space
def lift {n : Nat} (M : Machine n width) :=
  TrackProduct.lift (TrackProduct.plain 16 SATStamp.size)
    (SATLayout.convert (TrackProduct.lift SATStamp.view (TrackProduct.lift SATFlags.out M)))

variable (x : FormulaInput) (a : Ink)


def rows := SATMarkSweep.fill x SATStamp.blank (SATIndex.positions x).reverse
def base (p : Pins) := SATLayout.physical (SATStamp.board (rows x)
  (TrackProduct.joinTape SATFlags.out (SATVisit.track x) (box p empty (SATIndex.result x))))
def stack (p : Pins) := TrackProduct.joinTape (TrackProduct.plain 16 SATStamp.size) a (base x p)

theorem clean : stack x a empty = board (output x) a := by
  have h : base x empty = output x := rfl
  rw [stack,h]
  exact (show ∀ v : Base, TrackProduct.joinTape (TrackProduct.plain 16 SATStamp.size) a v =
    board v a from fun _ => rfl) _

theorem call {n : Nat} {M : Machine n width} {p q : Pins} {i j : Int} {t : Nat} {b : Bool}
    (h : Call M i (box p empty (SATIndex.result x)) t b j (box q empty (SATIndex.result x))) :
    Call (lift M) i (stack x a p) t b j (stack x a q) :=
  TrackProduct.call (TrackProduct.plain 16 SATStamp.size) a
    (SATLayout.call (TrackProduct.call SATStamp.view (fun j => SATPins.encode (rows x j))
      (TrackProduct.call SATFlags.out (SATVisit.track x) h)))

def decodeCell (z : Symbol space) : List Kind :=
  let cell := TrackProduct.read 16 SATStamp.size z
  let flags := SATPins.decode (TrackProduct.read 16 SATFlags.space (SATLayout.exchange cell.2)).1
  let ks := variants.filter (fun k => flags (SATStamp.index k))
  SATChoices.pick ks (SATChunk.unpack ks.length cell.1)

theorem read (p : Pins) (j : Nat) :
    decodeCell (stack x a p j) = SATPacked.active (output x) a j := by
  have eta : rowAt (output x) j = fun k => rows x j (SATStamp.index k) := by
    funext k
    simp only [rowAt,output,SATLayout.physical,SATLayout.twice,SATMarkSweep.output,
      SATStamp.board,TrackProduct.joinTape,SATStamp.view,TrackProduct.plain,
      TrackProduct.unpack,SATPins.roundtrip,rows]
  rw [SATPacked.active,eta]
  simp only [decodeCell,stack,base,TrackProduct.unpack,
    SATLayout.physical,SATLayout.twice,SATStamp.board,TrackProduct.joinTape,
    SATStamp.view,TrackProduct.plain,room,output,SATMarkSweep.output,rows,SATPins.roundtrip]

def probe (k : Kind) : Machine 3 space where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if k ∈ decodeCell z then 1 else 2,z,.stay⟩

theorem test (p : Pins) (j : Nat) (k : Kind) :
    Call (probe k) j (stack x a p) 1 (decide (k ∈ SATPacked.active (output x) a j))
      j (stack x a p) := by
  have v := InputCursor.unchanged (M := probe k) (i := j) (p := 0)
    (q := if k ∈ decodeCell (stack x a p j) then 1 else 2) (m := .stay)
    (s := stack x a p) rfl rfl rfl
  rw [Motion.offset,Int.add_zero] at v
  refine ⟨_,v,?_⟩
  rw [read]
  by_cases h : k ∈ SATPacked.active (output x) a j <;> simp [h,probe]

end ATL.Complexity.SATQueryTape
