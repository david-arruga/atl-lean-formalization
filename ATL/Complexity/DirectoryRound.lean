import ATL.Complexity.DirectoryCursor

/-! Move the cursor by one complete field, then return to the next
header position. A temporary scratch bit locates the return address. -/
namespace ATL.Complexity.DirectoryRound
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard MenuWindow
variable (x : GameInput) (st : List (Report x.states.val)) (i : Nat)
  (m : Tape 3) (mode : Bool)
local notation "N" => List.length (encodeGame x)

open DirectoryCursor

theorem place (h j : Nat) (l : h < j) (u : h < i) :
    Path (DirectoryCursor.machine mode) ⟨3,j,work x st empty m (active i h)⟩ (j-h+1)
      ⟨0,(h : Int)+1,seek x st i m j⟩ := by
  let v := change m j flag
  let y := work x st empty v (active i h)
  have a : Path (DirectoryCursor.machine mode) ⟨3,j,work x st empty m (active i h)⟩ 1
      ⟨4,(j : Int)-1,y⟩ := by
    apply writeAt x st empty m (active i h) (move := .left) j empty v (active i h) rfl
    · simp [DirectoryCursor.machine,(projections x st empty m (active i h) j).2.2.1]
      <;> simp [v,empty,change]
    · intro k ne; simp [v,change,ne]
  have b : Path (DirectoryCursor.machine mode) ⟨4,(j : Int)-1,y⟩
      (((j : Int)-1-h).toNat) ⟨4,h,y⟩ := by
    apply descend _ _ (by omega) rfl
    intro k gt _
    have g : scratch (y k) ≠ .input false := by
      unfold y
      rw [(projections ..).2.2.1]
      simp [active,change,ret,blank,show k ≠ h by omega]
      split <;> nofun
    simp [DirectoryCursor.machine,g]
  have c : Path (DirectoryCursor.machine mode) ⟨4,h,y⟩ 1 ⟨0,(h : Int)+1,seek x st i m j⟩ := by
    apply writeAt x st empty v (active i h) (move := .right) h empty v (ret i) rfl
    · obtain ⟨_,e,g,_⟩ := projections x st empty v (active i h) h
      have z : active i h h = .input false := by simp [active,change]
      have f := DirectoryCursor.clear i h (by omega)
      simp [DirectoryCursor.machine,e,g,z,f,empty]
    · intro k ne; simp [active,change,ne]
  rw [show j-h+1 = 1+((j : Int)-1-h).toNat+1 by omega]
  exact join (join a b) c

theorem unary (v : Tape alphabet) (j : Int) (n : Nat) (w : Word)
    (h : InputCursor.At (visible v) j (putHeader n w)) :
    Path (DirectoryCursor.machine true) ⟨2,j,v⟩ (n+1) ⟨3,j+(n+1 : Nat),v⟩ := by
  induction n generalizing j with
  | zero =>
    have e : WordStage.original (v j) = .input false := InputCursor.head h
    exact InputCursor.unchanged (m := .right) rfl rfl (by simp [DirectoryCursor.machine,e])
  | succ n ih =>
    have e : WordStage.original (v j) = .input true := InputCursor.head h
    have a : Path (DirectoryCursor.machine true) ⟨2,j,v⟩ 1 ⟨2,j+1,v⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl (by simp [DirectoryCursor.machine,e])
    have b := ih (j+1) (InputCursor.tail h)
    rw [show j+((n+1+1 : Nat) : Int) = j+1+(n+1 : Nat) by omega]
    simpa only [Nat.add_comm 1 (n+1)] using join a b

def Valid (fields : Bool) (w : Word) : Prop :=
  if fields then ∃ n : Nat, w = putHeader (n+1) [] else w.length = 1

theorem cross (h j : Nat) (w rest : Word) (ok : Valid mode w)
    (e : (encodeGame x).drop j = w ++ rest) :
    let v := work x st empty m (active i h)
    Path (DirectoryCursor.machine mode) ⟨if mode then 2 else 3,(j : Int)+1,v⟩
      (w.length-1) ⟨3,(j+w.length : Nat),v⟩ := by
  cases mode with
  | false =>
    have z : w.length = 1 := ok
    simp only [z,Int.natCast_add,Int.natCast_one]
    exact .refl _
  | true =>
    obtain ⟨n,rfl⟩ := (show ∃ n : Nat, w = putHeader (n+1) [] from ok)
    rw [← putHeader_append,List.nil_append] at e
    have z := readAt x st m (active i h) j _ e
    have a := unary _ _ n rest (InputCursor.tail z)
    rw [putHeader_length,List.length_nil,Nat.add_zero,show n+1+1-1 = n+1 by omega,
      show ((j+(n+1+1) : Nat) : Int) = (j : Int)+1+(n+1 : Nat) by omega]
    exact a

end ATL.Complexity.DirectoryRound
