import ATL.Complexity.StrideHandoff

/-! Erase interior tags on a return sweep. Neither endpoint, the
width marker nor any compact output bit is disturbed. -/
namespace ATL.Complexity.StrideCleanup
open Encoding FieldCell FieldDirectory StrideTape HitPrefix DecisionLink TickPath StrideHandoff

def machine : Machine 3 864 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    let t := (read x).1.tag
    if p == 0 then
      if t == .last then ⟨1,x,.left⟩ else ⟨0,x,.right⟩
    else if t == .first then ⟨2,x,.stay⟩ else ⟨1,StrideControl.label x .plain,.left⟩

variable (d : FieldDirectory.Row) (s : Tape 21) (xs : Word)
def current (i : Int) := tape (stage d i xs) s

theorem erase (p : Int) (lo : d.start < p) (hi : p < finish d) :
    Path machine ⟨1,p,current d s xs p⟩ 1 ⟨1,p-1,current d s xs (p-1)⟩ := by
  apply FieldLift.write (m := .left) rfl
  · have ne : partialTag d p p ≠ .first := by
      simp [partialTag,FieldDirectory.first,show p ≠ d.start by omega]
    have e : partialTag d (p-1) p = .plain := by
      rw [partialTag,if_neg (by omega)]
    simp [machine,current,tape,stage,unpack,ne,e,StrideControl.label]
  · intro j h
    have e := advance d (p-1) j (by omega)
    rw [show p-1+1 = p by omega] at e
    simp [current,tape,stage,e]

theorem descend (n : Nat) (lt : (d.start : Int)+n < finish d) :
    let i := (d.start : Int)+n
    Path machine ⟨1,i,current d s xs i⟩ n ⟨1,d.start,current d s xs d.start⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    have p := erase d s xs _ (by omega) lt
    rw [show (d.start : Int)+(↑(n+1 : Nat) : Int)-1 = (d.start : Int)+n by omega] at p
    simpa only [Nat.add_comm 1 n] using join p (ih (by omega))

theorem call :
    Call machine d.start (tape (layer d xs) s) (2*(finish d-d.start)+1) true
      d.start (current d s xs d.start) := by
  let v := tape (layer d xs) s
  have lt : d.start < finish d := by
    have := room d d.count
    have := d.nonempty
    unfold finish; omega
  have p : Path machine ⟨0,d.start,v⟩ ((finish d : Int)-d.start).toNat ⟨0,finish d,v⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i _ hi
    have e : tag d i ≠ .last := by
      rw [← lastTag]
      exact fun h => by have := (terminal ..).mp h; omega
    simp [machine,v,tape,unpack,layer,e]
  have z := InputCursor.unchanged (M := machine) (p := 0) (q := 1) (m := .left) rfl
    (show v (finish d) = _ from rfl) (by simp [machine,v,tape,unpack,layer,endTag])
  have e : current d s xs (finish d-1) = v := by
    have h : stage d (finish d-1) xs = layer d xs := by
      funext i
      have g : partialTag d (finish d-1) i = tag d i := by
        unfold partialTag
        split
        · rfl
        · exact (outside d _ (by omega)).symm
      simp [stage,g,layer]
    exact congrArg (fun a => tape a s) h
  have r := descend d s xs (finish d-d.start-1) (by omega)
  dsimp only at r
  rw [show (d.start : Int)+(↑(finish d-d.start-1 : Nat) : Int) = (finish d : Int)-1 by omega,e] at r
  let w := current d s xs d.start
  have g := InputCursor.unchanged (M := machine) (p := 1) (q := 2) (m := .stay) rfl
    (show w d.start = _ from rfl) (by simp [machine,w,current,stage,tape,unpack,StrideTape.initial])
  have total := join (join (join p z) r) g
  rw [show ((finish d : Int)-d.start).toNat+1+(finish d-d.start-1)+1 =
    2*(finish d-d.start)+1 by omega] at total
  exact ⟨_,total,rfl⟩

end ATL.Complexity.StrideCleanup
