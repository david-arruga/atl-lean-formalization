import ATL.Complexity.SATGroupTest

/-! Inspect a previous occurrence and return to it. Only flagged
occurrences strictly before the anchor require a group comparison. -/
namespace ATL.Complexity.SATVisit
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATFlags
open SATTrial SATLocate

def trial (k : Kind) : Program :=
  ⟨_,follow (keep (write .right true .stay))
    (BooleanLink.machine (fun b _ => b) (SATGroupTest.all k).2 SATTrial.cleanup)⟩

def price (n : Nat) := 4*SATGroupTest.price n + 2*n+10

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

def track := fill x blank (SATIndex.positions x).reverse
def bank (i : Nat) := TrackProduct.joinTape out (track x) (SATEarlier.bank x i)

theorem compare (pos : 0 < x.players) (e : Entry) (h : e ∈ entries x)
    (j : Nat) (m : Mark x j) :
    ∃ t ≤ price B, Call (trial e.kind).2 j (SATEarlier.bank x e.addr) t
      (SATGroupTest.different x e j) j (SATEarlier.bank x e.addr) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x j m
  have a := SATTrial.put x (anchor e.addr) .right j rfl
  rw [show update (anchor e.addr) .right (some j) = starts e.addr j by
    funext l; cases l <;> rfl] at a
  obtain ⟨_,ht,l,hl,path⟩ := SATGroupTest.inspect (p := starts e.addr j) pos h m rfl rfl j
    (by omega)
  have last := SATClear.remove x (starts e.addr j) .right l j hl rfl
  rw [show update (starts e.addr j) .right none = anchor e.addr by
    funext k; cases k <;> rfl] at last
  exact ⟨_,by unfold price; omega,pass (keeping empty a)
    (BooleanLink.call (fun b _ => b) path (keeping empty last))⟩

def active (z : Symbol space) : Bool :=
  let v := TrackProduct.read 0 width z
  v.1 == .input true && !(decode (TrackProduct.read 16 alphabet v.2).1 .left)

def probe : Machine 3 space where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if active z then 1 else 2,z,.stay⟩

def branch (k : Kind) (use : Bool) :=
  let M := TrackProduct.lift out (trial k).2
  if use then M else { M with answer := fun _ => some true }

def checker (k : Kind) := PaintLink.choose (branch k) probe

def selected (j : Nat) := SATDistinct.flag (SATDistinct.output x) j == .input true
def different (e : Entry) (j : Nat) := !selected x j || SATGroupTest.different x e j

theorem flag (i j : Nat) : active (bank x i j) = (selected x j && !(i == j)) := by
  simp [active,bank,TrackProduct.joinTape,out,TrackProduct.plain,track,SATEarlier.bank,box,TrackProduct.tape,TrackProduct.unpack,
    tags,roundtrip,flags,anchor,update,selected,SATDistinct.flag,SATDistinct.output,
    SATPhysical.physical,SATPhysical.twice,board]

theorem test (i j : Nat) : Call probe j (bank x i) 1
    (selected x j && !(i == j)) j (bank x i) := by
  have path := InputCursor.unchanged (M := probe) (s := bank x i) (i := j) (p := 0)
    (q := if active (bank x i j) then 1 else 2) (m := .stay) rfl rfl rfl
  rw [Motion.offset,Int.add_zero] at path
  refine ⟨_,path,?_⟩
  rw [flag]
  cases selected x j <;> cases (i == j) <;> rfl

theorem inspect (pos : 0 < x.players) (e : Entry) (h : e ∈ entries x)
    (j : Nat) (m : Mark x j) :
    ∃ t ≤ 1+price B, Call (checker e.kind) j (bank x e.addr) t
      ((e.addr == j) || different x e j) j (bank x e.addr) := by
  have a := test x e.addr j
  cases b : (selected x j && !(e.addr == j)) with
  | false =>
    rw [b] at a
    have skip : Call (branch e.kind false) j (bank x e.addr) 0 true j (bank x e.addr) :=
      ⟨_,.refl _,rfl⟩
    rw [show ((e.addr == j) || different x e j) = true by
      unfold different; cases u : selected x j <;> cases v : (e.addr == j) <;> simp [u,v] at b ⊢]
    exact ⟨_,by omega,PaintLink.call (branch e.kind) a skip⟩
  | true =>
    rw [b] at a
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨_,le,v⟩ := compare x pos e h j m
    rw [different,yes,show (e.addr == j) = false by simpa using no,Bool.false_or,Bool.not_true,Bool.false_or]
    exact ⟨_,Nat.add_le_add_left le 1,PaintLink.call (branch e.kind) a
      (TrackProduct.call out (track x) v)⟩

end ATL.Complexity.SATVisit
