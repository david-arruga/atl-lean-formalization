import ATL.Complexity.SATSite

/-! Address expressions on the prepared tape. Every route is a finite
machine. The two persistent addresses and all work flags survive it. -/
namespace ATL.Complexity.SATRoute
open Encoding SATPins SATTracks SATSite DecisionLink DecisionSeq TickPath

abbrev Program := Σ n, Machine n width
def seq (A B : Program) : Program := ⟨_,follow A.2 B.2⟩

def descend : Machine 3 21 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q z := if q == 1 && (BitTrack.read z).1 then ⟨2,z,.stay⟩ else ⟨1,z,.right⟩

variable (x : FormulaInput) (p : Pins)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem walk {i j : Nat} (h : Gap x i j) :
    Call descend i s (j-i+1) true j s := by
  obtain ⟨lt,hit,gap⟩ := h
  have first : Path descend ⟨0,i,s⟩ 1 ⟨1,(i : Int)+1,s⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have sweep (n : Nat) (le : i+1+n ≤ j) :
      Path descend ⟨1,(i : Int)+1,s⟩ n ⟨1,(i : Int)+1+n,s⟩ := by
    induction n with
    | zero => simp; exact .refl _
    | succ n ih =>
      have miss := gap (i+1+n) (by omega) (by omega)
      unfold Mark at miss
      simp only [Int.natCast_add,Int.natCast_one] at miss
      have step : Path descend ⟨1,(i : Int)+1+n,s⟩ 1 ⟨1,(i : Int)+1+n+1,s⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by simp [descend,miss])
      rw [show (i : Int)+1+((n+1 : Nat) : Int) = i+1+n+1 by omega]
      exact join (ih (by omega)) step
  have mid := sweep (j-(i+1)) (by omega)
  rw [show (i : Int)+1+((j-(i+1) : Nat) : Int) = j by omega] at mid
  unfold Mark at hit
  have last : Path descend ⟨1,j,s⟩ 1 ⟨2,j,s⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp [descend,hit])
  rw [show j-i+1 = 1+(j-(i+1))+1 by omega]
  exact ⟨2,join (join first mid) last,rfl⟩

def onData {n : Nat} (M : Machine n 21) : Program :=
  ⟨_,work (TrackProduct.lift (TrackProduct.plain 16 21) M)⟩

theorem onData_call {n : Nat} {M : Machine n 21} {i j : Int} {t : Nat} {b : Bool}
    (q : Pins) (h : Call M i s t b j s) :
    Call (onData M).2 i (box p q s) t b j (box p q s) :=
  working p (TrackProduct.call (TrackProduct.plain 16 21) (tags q) h)

def Hits (A : Program) (i cap : Nat) : Prop :=
  i ≤ B ∧ ∀ (q : Pins) (u : Nat), u ≤ B →
    ∃ t ≤ cap, Call A.2 u (box p q s) t true i (box p q s)

def origin (k : Key) : Program := ⟨_,keep (SATSeek.seek k)⟩
def down (A : Program) := seq A (onData descend)
def finish (A : Program) := seq A (onData SATEnd.machine)

variable {x p} {i j c : Nat} {A : Program}
theorem start {k : Key} (h : p k = some i) (m : Mark x i) :
    Hits x p (origin k) i (2*B+7) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x i m
  refine ⟨by omega,?_⟩
  intro q u hu
  exact ⟨_,by omega,keeping q (SATSeek.find x p k u i hu h)⟩

theorem Hits.child (a : Hits x p A i c) (h : Gap x i j) :
    Hits x p (down A) j (c+(B+1)) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x j h.2.1
  refine ⟨by omega,?_⟩
  intro q u hu
  obtain ⟨t,ht,run⟩ := a.2 q u hu
  exact ⟨_,by omega,pass run (onData_call x p q (walk x h))⟩

theorem Hits.endpoint (a : Hits x p A i c) (pos : 0 < x.players) (m : Mark x i) :
    Hits x p (finish A) (SATLocate.endpoint x i) (c+SATEnd.budget B) := by
  refine ⟨(SATLocate.bounds x i m).2,?_⟩
  intro q u hu
  obtain ⟨t,ht,run⟩ := a.2 q u hu
  obtain ⟨v,hv,body⟩ := SATEnd.call x pos i m
  exact ⟨_,Nat.add_le_add ht hv,pass run (onData_call x p q body)⟩

end ATL.Complexity.SATRoute
