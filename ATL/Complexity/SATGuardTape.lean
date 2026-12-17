import ATL.Complexity.SATGuardIndex

/-! The owner mask starts at cell three, aligned with the first
blank after the player's unary argument. -/
namespace ATL.Complexity.SATGuardTape
open TrackProduct DecisionLink SATProfileRepeat SATDigitLayout SATProfileStrip

abbrev width := size 1 SATDigitLayout.width
abbrev Test := Σ q, Machine q SATGuardTape.width
def Runs (M : Test) (s : Tape SATGuardTape.width) (b : Bool) (C : Nat) :=
  ∃ t ≤ C, Call M.2 0 s t b 0 s
def ownerView : View SATDigitLayout.width 1 where
  put a b := @TrackProduct.pack 1 SATDigitLayout.width b a
  get z := (TrackProduct.read 1 SATDigitLayout.width z).swap
  law a b := by rw [unpack]; rfl

def mask {n : Nat} (c : Vector Bool n) : Tape 1 := fun i =>
  if i < 3 then .blank else (c.toList[(i-3).toNat]?.map Symbol.input).getD .blank
def onData {q : Nat} (M : Machine q SATDigitLayout.width) := lift (plain 1 SATDigitLayout.width) M
def cursor {q : Nat} (M : Machine q 1) :=
  onData (SATDigitQuery.aux (wrapJ (wrapM (lift (plain SATProfileField.small 1) M))))
def localTest (M : SATDigitQuery.Test) : Test := ⟨_,onData M.2⟩

variable {n : Nat} (c : Vector Bool n) (ds : List Nat) (m j : Nat)
def state (a : Nat) := tape (mask c) (board ds (m+m) a m j [])

theorem index_call {q : Nat} {M : Machine q 1} {a b k : Nat} {i l : Int} {y : Bool}
    (h : Call M i (arg a 0) k y l (arg b 0)) :
    Call (cursor M) i (state c ds m j a) k y l (state c ds m j b) :=
  TrackProduct.call (plain 1 SATDigitLayout.width) (mask c)
    (TrackProduct.call (plain 1 E) (frame [] [] (m+m) ds)
      (TrackProduct.call alongJ (arg j 0) (TrackProduct.call alongM (arg m 0)
        (TrackProduct.call (plain SATProfileField.small 1) (SATProfileField.ready [] (m+m)) h))))

theorem advance (a : Nat) :
    Call (cursor SATGuardIndex.inc) 0 (state c ds m j a) (a+4+(3+(a+1+4)))
      true 0 (state c ds m j (a+1)) :=
  index_call c ds m j (SATGuardIndex.advance a)

theorem clear (a : Nat) :
    Call (cursor SATGuardIndex.reset) 0 (state c ds m j a) (2*(1*(a+1))+5+(3+5))
      true 0 (state c ds m j 0) :=
  index_call c ds m j (SATGuardIndex.clear a)

theorem data {a : Nat} {M : SATDigitQuery.Test} {y : Bool} {C : Nat}
    (h : SATDigitQuery.Runs M (board ds (m+m) a m j []) y C) :
    Runs (localTest M) (state c ds m j a) y C := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,ht,TrackProduct.call (plain 1 SATDigitLayout.width) (mask c) p⟩

end ATL.Complexity.SATGuardTape
