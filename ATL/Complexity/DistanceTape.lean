import ATL.Complexity.CompactStream

/-! Move the right endpoint of a known field leftwards while moving
a marker rightwards from the table end. The data track is passive. -/
namespace ATL.Complexity.DistanceTape
open FieldDirectory DecisionLink FieldCell TickPath

def ink (z : Big) (b : Option Bool) : Big :=
  pack {(read z).1 with out := b} (read z).2

def machine : Machine 8 864 where
  start := 0
  answer p := if p.val < 6 then none else some (p == 6)
  transition p x :=
    let a := (read x).1
    match p.val with
    | 0 => ⟨1,StrideControl.save x none,.left⟩
    | 1 => ⟨2,if a.saved.isSome then x else StrideControl.save x (some true),.right⟩
    | 2 => if a.out.isSome then ⟨3,ink x none,.right⟩ else ⟨2,x,.right⟩
    | 3 => ⟨4,ink x (some true),.left⟩
    | _ => match a.saved with
      | none => ⟨4,x,.left⟩
      | some true => ⟨6,x,.stay⟩
      | some false => ⟨7,StrideControl.save x none,.stay⟩

variable (tags : Int → Tag) (s : Tape 21)

def view (a : Int → Option Bool) (m : Option Int) := tape
  (fun j => ⟨tags j,if m = some j then some true else none,a j⟩) s

def fixed (h : Int) : Int → Option Bool := fun j => if j = h then some false else none
def pair (h p : Int) : Int → Option Bool := fun j => if j = p then some true else fixed h j

variable (h p k : Int)

theorem shrink (lo : h < p) :
    Path machine ⟨0,p,view tags s (pair h p) (some k)⟩ 1
      ⟨1,p-1,view tags s (fixed h) (some k)⟩ := by
  apply FieldLift.write (m := .left) rfl
  · simp [machine,view,tape,unpack,StrideControl.save,pair,fixed,show p ≠ h by omega]
  · intro j ne
    simp [view,tape,pair,ne]

theorem move (lo : h < p) :
    Path machine ⟨0,p,view tags s (pair h p) (some k)⟩ 2
      ⟨2,p,view tags s (if h = p-1 then fixed h else pair h (p-1)) (some k)⟩ := by
  let a := if h = p-1 then fixed h else pair h (p-1)
  have cmd : machine.transition 1 (view tags s (fixed h) (some k) (p-1)) =
      ⟨2,view tags s a (some k) (p-1),.right⟩ := by
    by_cases e : h = p-1
    · simp [a,e,machine,view,tape,unpack,fixed]
    · simp [a,e,machine,view,tape,unpack,fixed,pair,StrideControl.save,Ne.symm e]
  have z := FieldLift.write rfl cmd (v := view tags s a (some k)) (by
    intro j ne
    unfold a
    split <;> simp [view,tape,pair,ne])
  rw [show p-1+Motion.right.offset = p by simp [Motion.offset]] at z
  exact join (shrink tags s h p k lo) z

end ATL.Complexity.DistanceTape
