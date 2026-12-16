import ATL.Complexity.DirectoryLoop

/-! After the labels the cursor marks the first menu cell. Put a guard
one cell earlier and retain the cursor. After the menus replace the cursor
by the stop. Each pass restores the original instruction head. -/
namespace ATL.Complexity.DirectoryBridge
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard MenuWindow
variable (x : GameInput) (st : List (Report x.states.val)) (i : Nat)
  (m : Tape 3) (mode : Bool)
local notation "N" => List.length (encodeGame x)

open DirectoryCursor DecisionSeq

def install (fields : Bool) : Machine 3 alphabet where
  start := 0
  answer p := if p == 2 then some true else none
  transition p z :=
    if fields then ⟨2,paint z zero MenuCarry.stopCell (scratch z),.stay⟩
    else if p == 0 then ⟨1,z,.left⟩
    else ⟨2,paint z zero MenuCarry.guardCell (scratch z),.right⟩

def after (fields : Bool) (v : Tape 3) (j : Nat) :=
  if fields then change v j MenuCarry.stopCell
  else change (change v j flag) ((j : Int)-1) MenuCarry.guardCell

theorem setMark (j : Nat) :
    Call (install mode) j (seek x st i m j) (if mode then 1 else 2) true j
      (work x st empty (after mode m j) (ret i)) := by
  let v := change m j flag
  let z := work x st empty v (ret i)
  cases mode with
  | true =>
    have p : Path (install true) ⟨0,j,z⟩ 1
        ⟨2,(j : Int)+Motion.stay.offset,work x st empty (after true m j) (ret i)⟩ := by
      apply writeAt x st empty v (ret i) _ _ _ _ rfl
      · simp [install,(projections x st empty v (ret i) j).2.2.1,after]
        <;> simp [change,empty]
      · intro k ne; simp [after,change,ne,v]
    rw [show (j : Int)+Motion.stay.offset = j by simp [Motion.offset]] at p
    exact ⟨2,p,rfl⟩
  | false =>
    have a : Path (install false) ⟨0,j,z⟩ 1 ⟨1,(j : Int)-1,z⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl rfl
    have p : Path (install false) ⟨1,(j : Int)-1,z⟩ 1
        ⟨2,(j : Int)-1+Motion.right.offset,work x st empty (after false m j) (ret i)⟩ := by
      apply writeAt x st empty v (ret i) _ _ _ _ rfl
      · simp [install,(projections x st empty v (ret i) ((j : Int)-1)).2.2.1,after]
        <;> simp [change,empty]
      · intro k ne; simp [after,change,ne,v]
    rw [show (j : Int)-1+Motion.right.offset = j by simp [Motion.offset]] at p
    exact ⟨2,join a p,rfl⟩

abbrev body (fields : Bool) := follow (follow (DirectoryCursor.machine fields) (install fields))
  BoundaryWalk.done

theorem call (ws : List Word) (h j : Nat) (u v : Word)
    (ctrl : (encodeGame x).drop h = putHeader ws.length u)
    (rowBits : (encodeGame x).drop j = ws.flatten ++ v)
    (ok : ∀ w ∈ ws, DirectoryRound.Valid mode w)
    (lt : h < j) (bound : j+ws.flatten.length ≤ i) (cap : i ≤ N)
    (fresh : ∀ k, m k ≠ flag) (vac : ∀ n : Nat, j ≤ n → m n = .blank) :
    ∃ t ≤ (ws.length+1)*(2*N+3)+N+3, Call (body mode) h (seek x st i m j) t true i
      (work x st empty (after mode m (j+ws.flatten.length)) blank) := by
  obtain ⟨t,l,p⟩ := DirectoryLoop.loop x st i m mode ws h j u v ctrl rowBits ok lt bound cap fresh vac
  have g := pass (pass p (setMark x st i m mode _)) (BoundaryWalk.finish x i st empty _ _ bound)
  exact ⟨_,by split <;> omega,g⟩

end ATL.Complexity.DirectoryBridge
