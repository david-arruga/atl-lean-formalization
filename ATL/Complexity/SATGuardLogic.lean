import ATL.Complexity.SATGuardTape

/-! Restoring Boolean operations and owner-mask probes at a supplied
player. The presence test also handles the first absent player. -/
namespace ATL.Complexity.SATGuardLogic
open SATGuardTape DecisionLink DecisionSeq

def combine (f : Bool → Bool → Bool) (M N : Test) : Test := ⟨_,BooleanLink.machine f M.2 N.2⟩
def invert (M : Test) : Test :=
  ⟨_,PaintLink.choose (fun y => stop SATGuardTape.width (!y)) M.2⟩
def implies (M N : Test) : Test := invert ⟨_,follow M.2 (invert N).2⟩
def yes : Test := ⟨_,stop SATGuardTape.width true⟩
variable {M N : Test} {s : Tape SATGuardTape.width} {b c : Bool} {t u : Nat}

theorem both (f : Bool → Bool → Bool) (h : Runs M s b t) (k : Runs N s c u) :
    Runs (combine f M N) s (f b c) (t+u) := by
  obtain ⟨_,ht,p⟩ := h
  obtain ⟨_,hu,q⟩ := k
  exact ⟨_,Nat.add_le_add ht hu,BooleanLink.call f p q⟩

theorem flip (h : Runs M s b t) : Runs (invert M) s (!b) t := by
  obtain ⟨_,le,p⟩ := h
  exact ⟨_,le,PaintLink.call (fun y => stop SATGuardTape.width (!y)) p (stopped ..)⟩

theorem guard (h : Runs M s b t) (k : b = true → Runs N s c u) :
    Runs (implies M N) s (!b || c) (t+u) := by
  have a : Runs ⟨_,follow M.2 (invert N).2⟩ s (b && !c) (t+u) := by
    obtain ⟨_,ht,p⟩ := h
    cases b
    · exact ⟨_,by omega,fail _ p⟩
    · obtain ⟨_,hu,q⟩ := flip (k rfl)
      exact ⟨_,Nat.add_le_add ht hu,pass p q⟩
  simpa [implies] using flip a

theorem raise (h : Runs M s b t) (le : t ≤ u) : Runs M s b u := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,Nat.le_trans ht le,p⟩

def bit (present : Bool) (z : Symbol 1) :=
  if present then z != .blank else z == .input true
def probe (present : Bool) : Machine 3 1 where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z :=  ⟨if bit present z then 1 else 2,z,.stay⟩
def ownerProbe (p : Bool) := TrackProduct.lift ownerView (probe p)
def readOwner (p : Bool) : Test := ⟨_,follow (cursor (SATDigitPointer.scan .right))
  (BooleanLink.machine (fun y _ => y) (ownerProbe p)
    (cursor (SATDigitPointer.scan .left)))⟩
def more := readOwner true
def member := readOwner false
def price (n : Nat) := 2*n+9

variable {n : Nat} (owner : Vector Bool n) (ds : List Nat) (m j : Nat)
local notation "S" => state owner ds m j

theorem read (p : Bool) (a : Nat) (le : a ≤ n) :
    Runs (readOwner p) (S a) (bit p (mask owner (a+3 : Nat))) (price n) := by
  have u := index_call owner ds m j (SATGuardIndex.seek a)
  have v := index_call owner ds m j (SATGuardIndex.back a)
  let y := bit p (mask owner (a+3 : Nat))
  have z : Call (probe p) (a+3 : Nat) (mask owner) 1 y (a+3 : Nat) (mask owner) := by
    have q := InputCursor.unchanged (M := probe p) (s := mask owner) (i := (a+3 : Nat))
      (p := 0) (q := if y then 1 else 2) (m := .stay) rfl rfl rfl
    rw [Motion.offset,Int.add_zero] at q
    exact ⟨_,q,by cases y <;> rfl⟩
  exact ⟨_,by unfold price; omega,pass u (BooleanLink.call (fun y _ => y)
    (TrackProduct.call ownerView (SATDigitLayout.board ds (m+m) a m j []) z) v)⟩

theorem test (a : Nat) (le : a ≤ n) : Runs more (S a) (decide (a < n)) (price n) := by
  have p := read owner ds m j true a le
  by_cases lt : a < n
  · simpa [show ∀ z, ((Symbol.input z : Symbol 1) != .blank) = true from fun _ => rfl,more,bit,mask,lt,show ¬ (↑a : Int)+3 < 3 by omega] using p
  · have e : a = n := by omega
    subst a
    simpa [more,bit,mask,show ¬ (↑n : Int)+3 < 3 by omega] using p

theorem owns (a : Fin n) : Runs member (S a.val) owner[a.val] (price n) := by
  have p := read owner ds m j false a.val (Nat.le_of_lt a.isLt)
  simpa [show ∀ z, ((Symbol.input z : Symbol 1) == .input true) = z from fun z => by cases z <;> rfl,member,bit,mask,show ¬ (↑a.val : Int)+3 < 3 by omega] using p

end ATL.Complexity.SATGuardLogic
