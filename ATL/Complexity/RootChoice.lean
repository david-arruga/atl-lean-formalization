import ATL.Complexity.RootTarget

/-! Compute the accepting claim address from the deadline and a fixed root move. -/
namespace ATL.Complexity.RootChoice
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress RootSuccessors RootTarget
open Multiply (cleared)

variable {n a H k c : Nat} {w xs : Word} {t : Tape}

def scale (n a k : Nat) :=
  StateCount.affine (4-ClockRound.target k) (4-timeSlot k)
    (4-addressSlot k) (StateCount.base n a) (StateCount.base n a)

theorem scale_eq (n a H : Nat) :
    StateCount.base n a * H + StateCount.base n a = Circular.width H * cellCount n a := by
  unfold StateCount.base Circular.width
  grind

/-- The multiplier fits even if H is zero, when the final product gives no bound. -/
theorem scale_fit {B : Nat} (cap : ceiling n a H < B) :
    Circular.width H * cellCount n a < B := by
  have le : Circular.width H * cellCount n a ≤ claims n a H := by
    rw [claims,Nat.succ_mul]
    omega
  unfold ceiling stateCount at cap
  omega

def product (n a k : Nat) := Control.branch (scale n a k) (fun _ => StateCount.finish k)

/-- The factor m is compiled into control. The pair limit uses m = 1. -/
def scaled (m k : Nat) := Control.branch
  (StateCount.affine (4-ClockRound.target k) (4-timeSlot k) (4-addressSlot k) (4*m) (4*m))
  (fun _ => StateCount.finish k)

theorem scaled_eq (m H : Nat) : 4*m*H + 4*m = Circular.width H * m := by
  unfold Circular.width
  grind

theorem scaled_run (m : Nat) (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w)
    (room : Circular.width (deadline k w.length) * m < 2^widthAt c w)
    (fit : value xs + Circular.width (deadline k w.length) * m *
      deadline k w.length < 2^widthAt c w) :
    ∃ ys, ys.length = widthAt c w ∧
      value ys = value xs + Circular.width (deadline k w.length) * m *
        deadline k w.length ∧
      StateCount.Run c i (scaled m k) (layout (offset c 3 w) xs t)
        (layout (offset c 3 w) ys t) true := by
  obtain ⟨p,q,r⟩ := StateCount.placement k
  obtain ⟨hs,sz,clock,hval⟩ := s.clock
  have time := zero_slot s.counters.timeData
  have addr := zero_slot s.counters.addressData
  have zlen : (cleared c w).length = widthAt c w := List.length_replicate
  have zero : value (cleared c w) = 0 := Transfer.zeros _
  have F := frame s len
  have data : StateCount.Data c (ClockRound.target k) (timeSlot k) (addressSlot k) w
      (layout (offset c 3 w) xs t) hs (cleared c w) :=
    ⟨⟨s.counters.valid.replace ⟨3,by decide⟩ xs len,sz,zlen,
      F.other r.distinct r.distinct sz clock,F.other q.distinct q.distinct zlen time⟩,
      zlen,F.other q.tmpTarget q.tmpTarget zlen addr⟩
  obtain ⟨u,ms,f,one,d,mval,G⟩ := StateCount.affine_run i p data
    (4*m) (4*m)
    (by rw [zero,Nat.zero_add,hval,scaled_eq]; exact room)
  rw [zero,Nat.zero_add,hval,scaled_eq] at mval
  have last : Multiply.State c 5 (timeSlot k) (ClockRound.target k) 3 (addressSlot k)
      w u ms hs xs :=
    ⟨⟨⟨d.valid,sz,len,d.source,G.other q.distinct.symm q.distinct.symm len
      (stores_of_agreement _ _ _ t (fun _ _ _ => rfl))⟩,zlen,d.tmp⟩,d.targetWidth,d.target⟩
  obtain ⟨v,ys,two,e,val,L⟩ := Multiply.exact_accumulate i r last
    (by rwa [mval,hval])
  rw [mval,hval] at val
  have same : Transfer.Unchanged c 3 3 w t v := by
    intro j out _
    by_cases away : Transfer.Outside (offset c (timeSlot k) w) (widthAt c w) j
    · exact (L j away out).trans ((G j away away).trans (F j out out))
    · exact PreservingAdd.agree_digits time e.counter (by rwa [zlen])
  rw [recover s e.add.targetWidth e.add.target same] at two
  exact ⟨ys,e.add.targetWidth,val,Exec.branching (fun _ => StateCount.finish k) one
    (Silent.widen two (by unfold Multiply.low PreservingAdd.leftEnd Transfer.low offset; omega)
      (Nat.le_refl _))⟩

theorem product_run (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (fit : value xs + Circular.width (deadline k w.length) * cellCount n a *
      deadline k w.length < 2^widthAt c w) :
    ∃ ys, ys.length = widthAt c w ∧
      value ys = value xs + Circular.width (deadline k w.length) * cellCount n a *
        deadline k w.length ∧
      StateCount.Run c i (product n a k) (layout (offset c 3 w) xs t)
        (layout (offset c 3 w) ys t) true := by
  exact scaled_run (cellCount n a) i s len (scale_fit cap) fit

def lowPart (j : Nat) (s : Fin (3+a)) (q : Fin n) :=
  3 + (cellCount n a * j + ((1+n)*s.val + (1+q.val)))

def accept (k j : Nat) (s : Fin (3+a)) (q : Fin n) :=
  Control.branch (add k (lowPart j s q)) (fun _ => product n a k)

theorem accepting (D : Machine n a) (j : Circular.Index (deadline k w.length))
    (s : Fin (3+a)) (q : Fin n) (yes : D.answer q = some true)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Writes k (accept k j.val s q) (destination D j s q) c w := by
  intro t xs i ready len val
  have eq : PaddedIndex.marked (destination D j s q) = value xs + lowPart j.val s q +
      Circular.width (deadline k w.length) * cellCount n a * deadline k w.length := by
    rw [PaddedIndex.marked,destination_number,if_pos yes,← val,lowPart]
    omega
  have fit := IndexMarker.marked_fit cap (destination D j s q)
  rw [eq] at fit ⊢
  obtain ⟨ds,f,sz,v,one⟩ := add_run i ready len (lowPart j.val s q)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit)
  obtain ⟨ys,size,y,two⟩ := product_run i ready sz cap (by rwa [v])
  rw [v] at y
  exact ⟨ys,true,size,y,Exec.branching (fun _ => product n a k) one two⟩

/-- The machine description fixes the address, symbol and control. Only H varies. -/
def choose (D : Machine n a) (k j : Nat) (s : Fin (3+a)) (q : Fin n) :=
  if D.answer q = some true then accept k j s q else add k 2

theorem writes (D : Machine n a) (j : Circular.Index (deadline k w.length))
    (s : Fin (3+a)) (q : Fin n)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Writes k (choose D k j.val s q) (destination D j s q) c w := by
  unfold choose
  split
  · exact accepting D j s q ‹_› cap
  · rw [destination,if_neg ‹_›]
    exact lose k cap

theorem first (D : Machine n a) (k : Nat) :
    FirstField D k (choose D k 0 ⟨0,by omega⟩ (control D)) := by
  apply first_field
  intro c w cap
  exact writes D ⟨0,by unfold Circular.width; omega⟩ _ _ cap

end ATL.Complexity.RootChoice
