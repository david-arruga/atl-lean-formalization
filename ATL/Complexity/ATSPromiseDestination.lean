import ATL.Complexity.ATSPromiseValidation

/-! A checked destination field on arbitrary input. Rebuild the
prefix with each legal address and compare the entire word after
reinstalling the tentative suffix. Truncation cannot be hidden by
the total drop operation. -/
namespace ATL.Complexity.ATSPromise.Destination
open Encoding Listed ATSRetained.Family
open ATSPrintIndex (unary)

def result (q : Nat) (w : Word) := ((Field.dest q).run w).1

def matchesAt {q : Nat} (w : Word) (i : Fin q) :=
  w == putIndex i [] ++ w.drop (indexWidth q)

theorem exactMatch {q : Nat} (w : Word) (i : Fin q) :
    matchesAt w i = true ↔ ∃ r, result q w = some (i,r) := by
  simp only [matchesAt,beq_iff_eq,result,Field.exactRead]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨r,h⟩
    change w = putIndex i [] ++ r at h
    have l : (putIndex i []).length = indexWidth q := by simp [putIndex_length]
    rw [h,← l,List.drop_left]

def decodedValue (q : Nat) (w : Word) :=
  match result q w with
  | none => 0
  | some (i,_) => i.val

def piece {q : Nat} (w : Word) (i : Fin q) :=
  if matchesAt w i then unary i.val else []

theorem recover (q : Nat) (w : Word) :
    (List.finRange q).flatMap (piece w) = unary (decodedValue q w) := by
  unfold decodedValue
  cases h : result q w with
  | none =>
    have e (i : Fin q) : piece w i = [] := by simp [piece,exactMatch,h]
    simp [e,unary]
  | some a =>
    obtain ⟨i,r⟩ := a
    have e (j : Fin q) : piece w j = Address.candidate i j := by
      have g : putIndex j [] = putIndex i [] ↔ j = i := by
        constructor
        · intro u; apply Fin.ext; rw [← IndexOrder.index,← IndexOrder.index i,u]
        · rintro rfl; rfl
      simp [piece,exactMatch,h,Address.candidate,g,show i = j ↔ j = i from eq_comm]
    simp only [show piece w = Address.candidate i from funext e,Address.unique _ _ (List.nodup_finRange _),
      List.mem_finRange,if_true]

theorem remaining {q : Nat} {w r : Word} {i : Fin q} (h : result q w = some (i,r)) :
    w.drop (indexWidth q) = r := by
  have t := ((Field.dest q).exactRead ..).mp h
  change w = putIndex i [] ++ r at t
  have l : (putIndex i []).length = indexWidth q := by simp [putIndex_length]
  rw [t,← l,List.drop_left]

theorem read {X : Type} {C : Context X} {q : X → Nat} {w : X → Word}
    (a : Num C q) (pos : ∀ x, 0 < q x) (h : Emit C w) :
    Bit C (fun x => (result (q x) (w x)).isSome) ∧
    Num C (fun x => decodedValue (q x) (w x)) ∧
    Emit C (fun x => (w x).drop (indexWidth (q x))) := by
  have t : Emit C (fun x => (w x).drop (indexWidth (q x))) :=
    suffix (Address.width a pos) h (fun _ => false) true
  have u := Address.emit (C:=extend a) (n:=fun y => q y.1) (i:=fun y => y.2)
    (lift a a) (index a)
  have m : Bit (extend a) (fun y => matchesAt (w y.1) y.2) :=
    ((Guess.eqTest (lift a h) (append u (lift a t))).iff
      (q:=fun y => matchesAt (w y.1) y.2 = true) (by intro y; simp [matchesAt])).toBit
  refine ⟨?_,?_,t⟩
  · apply Test.toBit
    apply (Test.someIndex a (f:=fun x i => matchesAt (w x) i = true) (Test.bit m)).iff
    intro x
    simp only [exactMatch]
    cases result (q x) (w x) with
    | none => simp
    | some a => exact iff_of_true ⟨a.1,a.2,rfl⟩ rfl
  · unfold Num
    simp only [← recover]
    exact enumerate a (f:=fun x => piece (q:=q x) (w x))
      (branch m (index a) (fixed _ []))

end ATL.Complexity.ATSPromise.Destination
