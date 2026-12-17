import ATL.Complexity.SATCompare

/-! A persistent pair of addresses survives the comparison's cleanup.
Interchanging the two flag tracks preserves the input component. -/
namespace ATL.Complexity.SATTracks
open SATPins TrackProduct DecisionLink

abbrev width := size 16 alphabet
abbrev outer := plain 16 alphabet

def box (p q : Pins) (s : Tape 21) := tape (tags p) (store q s)

private def valid (z : SATPins.Cell) := pack (get z).1 (get z).2 == z

private def swapPair (x : Symbol 16) (z : SATPins.Cell) :=
  if valid z then ((get z).1,pack x (get z).2) else (x,z)

private theorem inverse (x : Symbol 16) (z : SATPins.Cell) :
    swapPair (swapPair x z).1 (swapPair x z).2 = (x,z) := by
  by_cases h : valid z = true
  · have eq := beq_iff_eq.mp h
    change pack (get z).1 (get z).2 = z at eq
    rw [show swapPair x z = ((get z).1,pack x (get z).2) by rw [swapPair,if_pos h]]
    simp only [swapPair,valid,SATPins.get,unpack,beq_self_eq_true,if_true]
    exact congrArg (fun y => (x,y)) eq
  · rw [show swapPair x z = (x,z) by rw [swapPair,if_neg h]]
    exact if_neg h

def reversed : View 16 alphabet where
  put x z := pack (swapPair x z).1 (swapPair x z).2
  get c := let p := read 16 alphabet c; swapPair p.1 p.2
  law x z := by simp only [unpack,inverse]

theorem switch (p q : Pins) (s : Tape 21) :
    joinTape reversed (tags q) (store p s) = box p q s := by
  funext i
  simp only [joinTape,reversed,store,box,tape,swapPair,valid,SATPins.get,unpack,
    beq_self_eq_true,if_true]

abbrev work {n : Nat} (M : Machine n alphabet) := lift outer M
abbrev keep {n : Nat} (M : Machine n alphabet) := lift reversed M

variable {n : Nat} {M : Machine n alphabet} {i j : Int} {t : Nat} {b : Bool}
  {p q : Pins} {s : Tape 21}

theorem working (r : Pins) (h : Call M i (store p s) t b j (store q s)) :
    Call (work M) i (box r p s) t b j (box r q s) :=
  TrackProduct.call outer (tags r) h

theorem keeping (r : Pins) (h : Call M i (store p s) t b j (store q s)) :
    Call (keep M) i (box p r s) t b j (box q r s) := by
  have a := TrackProduct.call reversed (tags r) h
  rw [switch,switch] at a
  exact a

end ATL.Complexity.SATTracks
