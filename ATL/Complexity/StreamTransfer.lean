import ATL.Complexity.SuccessorStream

/-! Equality of the data interfaces, with separate local
machine calls. Extracting a list here is a specification only. -/
namespace ATL.Complexity.StreamTransfer
open Encoding FieldCell RegionPass DecisionLink SuccessorStream

def extract (v : Tape 864) (j n : Nat) :=
  (List.range n).map fun i => (read (v (j+i : Nat))).1.out

variable (x : GameInput) (s : Fin x.states.val) (c : Vector Bool x.players.val)
  (r : Report x.states.val)

theorem exactBits :
    extract (output x s r) (WordAddress.start x s) (entries (x.rows s).menus) =
      (GameQuery.hits x s r).map some := by
  unfold extract
  apply List.ext_getElem (by simp [GameQuery.length])
  intro i l u
  rw [List.getElem_map,List.getElem_range,List.getElem_map,bit]

theorem complete :
    ∃ t ≤ 21*((encodeGame x).length+2)^3, ∃ v,
      Call SuccessorStream.machine (ReadoutPrefix.limit x) (DistanceStream.input x s r) t true
        (WordAddress.start x s) v ∧
      extract v (WordAddress.start x s) (entries (x.rows s).menus) =
        (GameQuery.hits x s r).map some ∧
      ∀ j, (read (v j)).2 = HitField.source (encodeGame x) r j := by
  obtain ⟨t,l,p⟩ := SuccessorStream.call x s r
  exact ⟨t,l,_,p,exactBits x s r,data x s r⟩

def targetFrame (v : Tape 864) (l y z : WidthControl.Strip) :=
  FrameLayout.input (FrameLayout.menus (x.rows s).menus) c.toList
    ((extract v (WordAddress.start x s) (entries (x.rows s).menus)).filterMap id) l y z

theorem frame (l y z : WidthControl.Strip) :
    targetFrame x s c (output x s r) l y z = GameQuery.frame x s c r l y z := by
  rw [targetFrame,exactBits]
  have e (w : Word) : (w.map some).filterMap id = w := by
    induction w <;> simp_all
  rw [e]
  rfl

theorem query (l y z : WidthControl.Strip) :
    let i := GameQuery.position x s l
    let v := targetFrame x s c (output x s r) l y z
    ∃ t ≤ 21*((encodeGame x).length+2)^3, Call FrameQuery.machine i v t
      (atS (RegionPass.next x c r) s) i v := by
  dsimp only
  rw [frame]
  exact GameQuery.call x s c r l y z

end ATL.Complexity.StreamTransfer
