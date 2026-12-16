import ATL.Complexity.BoundaryCall

/-! A unary header drives an independent row cursor. In label mode a unit
costs one row cell. In menu mode it consumes an entire unary field. -/
namespace ATL.Complexity.DirectoryCursor
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard MenuWindow
variable (x : GameInput) (st : List (Report x.states.val)) (i : Nat)
  (m : Tape 3) (mode : Bool)
local notation "N" => List.length (encodeGame x)

def machine (fields : Bool) : Machine 7 alphabet where
  start := 0
  answer p := if p == 6 then some true else none
  transition p z :=
    if p == 0 then
      if WordStage.original z == .input true then
        ⟨1,paint z zero (sign z) (.input false),.right⟩
      else ⟨5,z,.right⟩
    else if p == 1 then
      if sign z == flag then
        ⟨if fields then 2 else 3,paint z zero .blank (scratch z),.right⟩
      else ⟨1,z,.right⟩
    else if p == 2 then ⟨if WordStage.original z == .input true then 2 else 3,z,.right⟩
    else if p == 3 then ⟨4,paint z zero flag (scratch z),.left⟩
    else if p == 4 then
      if scratch z == .input false then ⟨0,paint z zero (sign z) .blank,.right⟩
      else ⟨4,z,.left⟩
    else if sign z == flag then ⟨6,z,.stay⟩ else ⟨5,z,.right⟩

def active (h : Nat) := change (ret i) h (.input false)
def atPos (j : Nat) (p : Tape 72) := work x st empty (change m j flag) p
def seek (j : Nat) := atPos x st m j (ret i)
def visible (v : Tape alphabet) : Tape 9 := fun j => WordStage.original (v j)

theorem readAt (b : Tape 3) (p : Tape 72) (j : Nat) (w : Word)
    (e : (encodeGame x).drop j = w) :
    InputCursor.At (visible (work x st empty b p)) j w := by
  intro n _
  subst w
  simp only [visible,← Int.natCast_add,data,Machine.initialTape,
    if_neg (by omega : ¬ ((j+n : Nat) : Int) < 0),Int.toNat_natCast,List.getElem?_drop]
  cases (encodeGame x)[j+n]? <;> rfl

theorem clear (j : Int) (ne : j ≠ i) : ret i j = .blank := by
  simp [ret,change,ne,blank]

theorem enter (h j : Nat) (l : h < j) (start : (encodeGame x)[h]? = some true)
    (fresh : ∀ k, m k ≠ flag) (vac : m j = .blank) :
    Path (machine mode) ⟨0,h,seek x st i m j⟩ (j-h+1)
      ⟨if mode then 2 else 3,(j : Int)+1,work x st empty m (active i h)⟩ := by
  let u := change m j flag
  let v := atPos x st m j (active i h)
  have a : Path (machine mode) ⟨0,h,seek x st i m j⟩ 1 ⟨1,(h : Int)+1,v⟩ := by
    apply writeAt x st empty u (ret i) (move := .right) h empty u (active i h) rfl
    · simp [machine,data,Machine.initialTape,show ¬ (h : Int) < 0 by omega,start,
        (projections x st empty u (ret i) h).2.1,empty,active,change]
    · intro k ne; simp [active,change,ne]
  have b : Path (machine mode) ⟨1,(h : Int)+1,v⟩ ((j-(h+1 : Int)).toNat) ⟨1,j,v⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k _ lt
    have g : sign (v k) ≠ flag := by
      change sign (work x st empty u (active i h) k) ≠ _
      rw [(projections ..).2.1,show u k = m k by simp [u,change,show k ≠ j by omega]]
      exact fresh k
    simp [machine,g]
  have c : Path (machine mode) ⟨1,j,v⟩ 1
      ⟨if mode then 2 else 3,(j : Int)+1,work x st empty m (active i h)⟩ := by
    apply writeAt x st empty u (active i h) (move := .right) j empty m (active i h) rfl
    · obtain ⟨_,e,g,_⟩ := projections x st empty u (active i h) j
      have z : u j = flag := by simp [u,change]
      simp [machine,e,g,z,empty,vac]
    · intro k ne; simp [u,change,ne]
  rw [show j-h+1 = 1+((j : Int)-(h+1 : Int)).toNat+1 by omega]
  exact join (join a b) c

end ATL.Complexity.DirectoryCursor
