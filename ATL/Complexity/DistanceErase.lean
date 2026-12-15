import ATL.Complexity.DistanceStream

/-! Clear the distance marker beyond the exclusive table end. A true
output inside the table must never be mistaken for this marker. -/
namespace ATL.Complexity.DistanceErase
open Encoding FieldDirectory FieldCell DecisionLink TickPath

def machine : Machine 4 864 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x :=
    let a := (read x).1
    match p.val with
    | 0 => ⟨if a.tag == .last then 1 else 0,x,.right⟩
    | 1 => if a.out.isSome then ⟨2,DistanceTape.ink x none,.left⟩ else ⟨1,x,.right⟩
    | _ => if a.tag == .first then ⟨3,x,.stay⟩ else ⟨2,x,.left⟩

variable (d : FieldDirectory.Row) (s : Tape 21) (xs : Word)

def clean : Layer := fun j =>
  ⟨if j = d.start then .first else if j = finish d then .last else .plain,
    if j < d.start then none else xs[(j-d.start).toNat]?,none⟩

theorem unused (len : xs.length = d.count) (j : Int) (lo : finish d ≤ j) :
    (clean d xs j).out = none := by
  have h : d.start+d.count ≤ finish d := room d d.count
  simp only [clean,List.getElem?_eq_none (by omega : xs.length ≤ (j-d.start).toNat),ite_self]

theorem same (j : Int) (ne : j ≠ StrideTape.limit d) :
    CompactStream.layout d xs j = clean d xs j := by
  simp [CompactStream.layout,clean,ne]

theorem erase (len : xs.length = d.count) :
    let k := StrideTape.limit d
    Path machine ⟨1,k,tape (CompactStream.layout d xs) s⟩ 1 ⟨2,k-1,tape (clean d xs) s⟩ := by
  apply FieldLift.write (m := .left) rfl
  · have e := unused d xs len (StrideTape.limit d) (by have := StrideTape.beyond d; omega)
    simp only [clean] at e
    simp only [machine,tape,unpack,CompactStream.layout,DistanceTape.ink,clean,e,if_true]
    rfl
  · intro j ne
    rw [tape,tape,same d xs j ne]

theorem call (len : xs.length = d.count) :
    let k := StrideTape.limit d
    Call machine d.start (tape (CompactStream.layout d xs) s)
      (2*(k-d.start).toNat+1) true d.start (tape (clean d xs) s) := by
  let k := StrideTape.limit d
  let a := tape (CompactStream.layout d xs) s
  let v := tape (clean d xs) s
  have e : d.start < finish d := by
    have := d.nonempty
    have z := room d d.count
    unfold finish; omega
  have l : (finish d : Int) < k := StrideTape.beyond d
  have p : Path machine ⟨0,d.start,a⟩ ((finish d : Int)-d.start).toNat ⟨0,finish d,a⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i _ hi
    have ne : (CompactStream.layout d xs i).tag ≠ .last := by
      simp [CompactStream.layout,show i ≠ (finish d : Int) by omega]; split <;> exact nofun
    simp [machine,a,tape,unpack,ne]
  have cmd : machine.transition 0 (a (finish d)) = ⟨1,a (finish d),.right⟩ := by
    simp [machine,a,tape,unpack,CompactStream.layout,show (finish d : Int) ≠ d.start by omega]
  have b := InputCursor.unchanged rfl (show a (finish d) = _ from rfl) cmd
  have g : Path machine ⟨1,(finish d : Int)+1,a⟩ (k-(finish d+1 : Int)).toNat ⟨1,k,a⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i lo hi
    have u := unused d xs len i (by omega)
    simp [machine,a,tape,unpack,same d xs i (by change i ≠ k; omega),u]
  have r : Path machine ⟨2,k-1,v⟩ (k-1-d.start).toNat ⟨2,d.start,v⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro i lo _
    have ne : (clean d xs i).tag ≠ .first := by
      simp [clean,show i ≠ d.start by omega]; split <;> exact nofun
    simp +decide [machine,v,tape,unpack,ne]
  have z := InputCursor.unchanged (M := machine) (p := 2) (q := 3) (m := .stay) rfl
    (show v d.start = _ from rfl) (by simp +decide [machine,v,tape,unpack,clean])
  rw [show (d.start : Int)+Motion.stay.offset = d.start by simp [Motion.offset]] at z
  have h := join (join (join (join (join p b) g) (erase d s xs len)) r) z
  rw [show ((finish d : Int)-d.start).toNat+1+(k-(finish d+1 : Int)).toNat+1+
    (k-1-d.start).toNat+1 = 2*(k-d.start).toNat+1 by omega] at h
  exact ⟨_,h,rfl⟩

end ATL.Complexity.DistanceErase
