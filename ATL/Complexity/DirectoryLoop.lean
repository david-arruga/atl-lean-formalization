import ATL.Complexity.DirectoryRound

/-! The list is a proof index. The machine stops when the unary header
ends and seeks the final cursor position without reading the next field. -/
namespace ATL.Complexity.DirectoryLoop
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard MenuWindow
variable (x : GameInput) (st : List (Report x.states.val)) (i : Nat)
  (m : Tape 3) (mode : Bool)
local notation "N" => List.length (encodeGame x)

open DirectoryCursor DirectoryRound
local notation "F" => DirectoryCursor.machine mode

theorem done (h j : Nat) (lt : h < j) (e : (encodeGame x)[h]? = some false)
    (fresh : ∀ k, m k ≠ flag) :
    Call (F) h (seek x st i m j) (j-h+1) true j (seek x st i m j) := by
  let v := seek x st i m j
  have a : Path (F) ⟨0,h,v⟩ 1 ⟨5,(h : Int)+1,v⟩ := by
    apply InputCursor.unchanged (m := .right) rfl rfl
    simp [DirectoryCursor.machine,v,seek,atPos,data,Machine.initialTape,e,show ¬ (h : Int) < 0 by omega]
  have z (k : Int) : sign (v k) = change m j flag k := (projections ..).2.1
  have b : Path (F) ⟨5,(h : Int)+1,v⟩ ((j-(h+1 : Int)).toNat) ⟨5,j,v⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k _ u
    simp [DirectoryCursor.machine,z,change,show k ≠ j by omega,fresh]
  have c : Path (F) ⟨5,j,v⟩ 1 ⟨6,(j : Int)+Motion.stay.offset,v⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [DirectoryCursor.machine,z,change]
  rw [show (j : Int)+Motion.stay.offset = j by simp [Motion.offset]] at c
  rw [show j-h+1 = 1+((j : Int)-(h+1 : Int)).toNat+1 by omega]
  exact ⟨6,join (join a b) c,rfl⟩

theorem loop (ws : List Word) (h j : Nat) (u v : Word)
    (ctrl : (encodeGame x).drop h = putHeader ws.length u)
    (rowBits : (encodeGame x).drop j = ws.flatten ++ v)
    (ok : ∀ w ∈ ws, Valid mode w)
    (lt : h < j) (bound : j+ws.flatten.length ≤ i) (cap : i ≤ N)
    (fresh : ∀ k, m k ≠ flag) (vac : ∀ n : Nat, j ≤ n → m n = .blank) :
    ∃ t ≤ (ws.length+1)*(2*N+3), Call (F) h (seek x st i m j) t true
      (j+ws.flatten.length : Nat) (seek x st i m (j+ws.flatten.length)) := by
  induction ws generalizing h j with
  | nil =>
    have e : (encodeGame x)[h]? = some false := by
      have g := congrArg (fun w : Word => w[0]?) ctrl
      simpa [putHeader] using g
    simp only [List.flatten_nil,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.one_mul] at *
    exact ⟨_,by omega,done x st i m mode h j lt e fresh⟩
  | cons w ws ih =>
    rw [List.length_cons,putHeader] at ctrl
    rw [List.flatten_cons,List.append_assoc] at rowBits
    simp only [List.flatten_cons,List.length_append,← Nat.add_assoc] at bound ⊢
    have len : 0 < w.length := by
      have z := ok w (by simp)
      unfold Valid at z
      split at z
      · obtain ⟨n,rfl⟩ := z; simp [putHeader_length]
      · omega
    have e : (encodeGame x)[h]? = some true := by
      have g := congrArg (fun w : Word => w[0]?) ctrl
      simpa using g
    have a := enter x st i m mode h j lt e fresh (vac j (by omega))
    have b := cross x st i m mode h j w _ (ok w (by simp)) rowBits
    have c := place x st i m mode h (j+w.length) (by omega) (by omega)
    have path := join (join a b) c
    rw [← Int.natCast_succ] at path
    obtain ⟨t,l,p,q,y⟩ := ih (h+1) (j+w.length)
      (by rw [← List.drop_drop,ctrl]; rfl)
      (by rw [← List.drop_drop,rowBits,List.drop_left])
      (fun z hz => ok z (by simp [hz])) (by omega) bound (fun n g => vac n (by omega))
    have combined := join path q
    rw [List.length_cons,Nat.succ_mul (ws.length+1)]
    exact ⟨_,by omega,p,combined,y⟩

end ATL.Complexity.DirectoryLoop
