import ATL.Complexity.AtomRegister

/-! Shuttle between a pinned candidate label and the marked last
zero of the atom tag. A final underflow triggers exact restoration. -/
namespace ATL.Complexity.LabelControl
open Encoding AtomRegister RegionTape DecisionLink TickPath

abbrev P := Fin 8
def unpack : Symbol 21 → Option (Bool × Bool)
  | .input b => some (b,b)
  | .work i => if i == 12 then some (false,true) else if i == 13 then some (true,false) else none
  | _ => none

def retreat (more : Bool) (x : Symbol 21) : Instruction 8 21 :=
  if x = pin false ∨ x = pin true then
    ⟨if more then 0 else 7,.input (x == pin true),if more then .right else .stay⟩
  else ⟨if more then 5 else 6,x,.left⟩

def machine : Machine 8 21 where
  start := 0
  answer p := if p == 7 then some true else none
  transition p x :=
    match p.val with
    | 0 => match x with
      | .input b => ⟨1,pin b,.right⟩
      | _ => ⟨7,x,.stay⟩
    | 1 => if x = fence then ⟨2,x,.right⟩ else ⟨1,x,.right⟩
    | 2 => if (unpack x).isSome then ⟨2,x,.right⟩ else ⟨3,x,.left⟩
    | 3 => match unpack x with
      | some (o,b) => ⟨if b then 5 else 3,digit o (!b),.left⟩
      | none => ⟨4,x,.right⟩
    | 4 => match unpack x with
      | some (o,_) => ⟨4,.input o,.right⟩
      | none => ⟨6,x,.left⟩
    | 5 => retreat true x
    | _ => retreat false x

theorem decode (o b : Bool) : unpack (digit o b) = some (o,b) := by
  cases o <;> cases b <;> rfl

theorem live (p : P) (h : p ≠ 7) : machine.answer p = none := by simp [machine,h]

theorem go (s : Tape 21) (i : Int) (p q : P) (m : Motion) (h : p ≠ 7)
    (cmd : machine.transition p (s i) = ⟨q,s i,m⟩) :
    Path machine ⟨p,i,s⟩ 1 ⟨q,i+m.offset,s⟩ :=
  InputCursor.unchanged (live p h) rfl cmd

theorem alter (s : Tape 21) (i : Int) (x y : Symbol 21) (p q : P) (m : Motion)
    (h : p ≠ 7) (cmd : machine.transition p x = ⟨q,y,m⟩) :
    Path machine ⟨p,i,write s i x⟩ 1 ⟨q,i+m.offset,write s i y⟩ := by
  have a := CellSweep.changeCell (s := write s i x) (i := i)
    (live p h) (by simp [RegionTape.write]) cmd
  have e : write (write s i x) i y = write s i y := by
    funext j; by_cases eq : j = i <;> simp [RegionTape.write,eq]
  rw [e] at a
  exact a

theorem scan (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length)
    (endAt : unpack (s (k+os.length+1)) = none) :
    let v := field s k os bs
    Path machine ⟨2,k+1,v⟩ (os.length+1) ⟨3,k+os.length,v⟩ := by
  let v := field s k os bs
  have h := CellSweep.right (M := machine) (p := 2) (s := v) (k+1) os.length rfl (by
    intro i l u
    obtain ⟨o,b,e⟩ := inside s k os bs eq i (by omega) (by omega)
    unfold v; rw [e]; cases o <;> cases b <;> rfl)
  have z := go v (k+os.length+1) 2 3 .left (by decide) (by
    change (if (unpack _).isSome then _ else _) = _
    unfold v
    rw [AtomRegister.outside s k os bs (k+os.length+1) (by omega),endAt]; rfl)
  rw [show k+os.length+1+Motion.left.offset = k+os.length by simp [Motion.offset]; omega] at z
  rw [show k+1+os.length = k+os.length+1 by omega] at h
  exact join h z

end ATL.Complexity.LabelControl
