import ATL.Complexity.Residue

/-! Silent arithmetic on the outer pair counter, preserving every other cell. -/
namespace ATL.Complexity.PairShift
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop ClaimAddress

variable {n a k c m j : Nat} {w : Word} {t u v : Tape} {R S : Routine}

def Effect (c k : Nat) (w : Word) (R : Routine) (t : Tape) (j : Nat) :=
  ∃ u f, Call (0 : Position w) (offset c 5 w) R t u f [] ∧ Bank c k w u j ∧
    RootLoop.Frame c w t u

def seq (R S : Routine) := Control.branch R (fun _ => S)

theorem Effect.thenDo (h : Effect c k w R t m)
    (next : ∀ {u}, Bank c k w u m → Effect c k w S u j) :
    Effect c k w (seq R S) t j := by
  obtain ⟨u,f,one,s,F⟩ := h
  obtain ⟨v,g,two,last,G⟩ := next s
  exact ⟨v,g,branch (fun _ => S) one two,last,fun x a b => (G x a b).trans (F x a b)⟩

theorem same (s : Bank c k w t m) (r : Bank c k w u m)
    (fr : RootLoop.Frame c w t u) : u = t := by
  obtain ⟨xs,len,old,val⟩ := s.address
  obtain ⟨ys,sz,new,eq⟩ := r.address
  have e := PreservingAdd.unique_bits (len.trans sz.symm) (val.trans eq.symm)
  subst ys
  funext x
  by_cases out : Transfer.Outside (offset c 4 w) (widthAt c w) x
  · exact fr x out out
  · exact PreservingAdd.agree_digits old new (by rwa [len])

theorem down (s : Bank c k w t m) (pos : 0 < m) :
    Effect c k w (Decrement.dec 1) t (m-1) := by
  obtain ⟨xs,len,old,val⟩ := s.address
  have dec := Decrement.remote_exec (0 : Position w) 0 s.valid (by decide : 4+(0+1)<6) len old
  obtain ⟨_,eq⟩ := Decrement.positive xs (by omega)
  exact ⟨_,_,quiet dec,RootLoop.replace s.ready s.valid ((Decrement.length_pred xs).trans len)
    (by rw [eq,val]),fun _ h _ => Transfer.outside_write old (Decrement.length_pred xs)
      (by rwa [len])⟩

def add (k a b : Nat) := StateCount.affine (5-ClockRound.target k) 1 (5-timeSlot k) a b

theorem plus (s : Bank c k w t m) (a b : Nat)
    (fit : m + a * deadline k w.length + b < 2^widthAt c w) :
    Effect c k w (add k a b) t (m + a * deadline k w.length + b) := by
  obtain ⟨xs,len,old,val⟩ := s.address
  obtain ⟨ds,sz,clock,eq⟩ := s.ready.clock
  obtain ⟨p,h,_,lt⟩ := positions k
  have place : PreservingAdd.Positions 6 (ClockRound.target k) 4 (timeSlot k) 5 :=
    ⟨⟨by omega,by omega,by decide,by decide⟩,h,Nat.ne_of_lt p.tmpLeft,
      Nat.lt_trans p.tmpLeft (by decide)⟩
  have data : PreservingAdd.Triple c 6 (ClockRound.target k) 4 (timeSlot k) w t
      ds xs (Multiply.cleared c w) :=
    ⟨⟨s.valid,sz,len,clock,old⟩,List.length_replicate,RootTarget.zero_slot s.ready.counters.timeData⟩
  obtain ⟨u,ys,f,run,d,v,F⟩ := StateCount.affine_at 0 place data a b (by rwa [val,eq])
  rw [val,eq] at v
  exact ⟨u,f,quiet run,⟨RootLoop.ready_below s.ready d.valid
    (fun x hx => F x (.inl (by omega)) (.inl (by omega))),d.valid,ys,d.targetWidth,d.target,v⟩,F⟩

def minusWidth (k : Nat) :=
  Control.branch (RootTarget.clockAdd k 4 4).farther (fun _ =>
    Control.branch (RegisterLoop.untilTrue (TimeBoundary.bodyCall 2 (5-timeSlot k) 1))
      (fun _ => RegisterLoop.untilTrue (InputLookup.step (5-timeSlot k))))

theorem minus (s : Bank c k w t m)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lo : Circular.width (deadline k w.length) ≤ m) :
    Effect c k w (minusWidth k) t (m-Circular.width (deadline k w.length)) := by
  let W := Circular.width (deadline k w.length)
  have room : W < 2^widthAt c w := (capacity _ _ _ cap).2
  have len : (Multiply.cleared c w).length = widthAt c w := List.length_replicate
  have zero : value (Multiply.cleared c w) = 0 := Transfer.zeros _
  have E : value (Multiply.cleared c w) + 4*deadline k w.length + 4 = W := by
    unfold W Circular.width
    omega
  obtain ⟨ds,f,sz,val,one⟩ := RootTarget.clock_add_run 0 s.ready len 4 4 (by rwa [E])
  rw [E] at val
  rw [s.ready.counters.scratch] at one
  have valid := s.valid.replace ⟨3,by decide⟩ ds sz
  have load := farther (s.valid.neighbours 4 (by decide)) (valid.neighbours 4 (by decide))
    (quiet one)
  obtain ⟨xs,size,old,xval⟩ := s.address
  have p := (positions k).1
  have place : PreservingAdd.Positions 6 3 (timeSlot k) 4 5 :=
    ⟨⟨p.tmpTarget.symm,by decide,Nat.lt_trans p.tmpLeft (by decide),by decide⟩,
      by decide,(Nat.ne_of_lt p.tmpLeft).symm,by decide⟩
  have F := RootTarget.frame s.ready sz
  have time := RootTarget.zero_slot s.ready.counters.timeData
  have data : PreservingAdd.Triple c 6 3 (timeSlot k) 4 w (layout (offset c 3 w) ds t)
      ds (Multiply.cleared c w) xs :=
    ⟨⟨valid,sz,len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      F.other p.tmpTarget p.tmpTarget len time⟩,size,F.other (by decide) (by decide) size old⟩
  obtain ⟨u,ys,ts,tr,G,d,_,z,eq⟩ := TimeBoundary.subtract_trace 0 place data
    (by rw [val,zero,Nat.add_zero]; exact room)
  have value_eq : value ts = m-W := by
    have small := fits ts
    rw [d.tmpWidth] at small
    rw [val,xval] at eq
    change W ≤ m at lo
    cases z with
    | zero => rw [Nat.zero_mul] at eq; omega
    | succ z => rw [Nat.succ_mul] at eq; omega
  let v := RegisterLoop.cleared c (timeSlot k) w u
  have clear := (ClaimInit.countdown 0 place.target place.home d.valid d.targetWidth d.target).execution
  have frame : RootLoop.Frame c w t v := by
    intro x h _
    by_cases g : Transfer.Outside (offset c (timeSlot k) w) (widthAt c w) x
    · have unchanged : v x = u x := Transfer.outside_write d.target
        (len.trans d.targetWidth.symm) (by rwa [d.targetWidth])
      by_cases a : Transfer.Outside (offset c 3 w) (widthAt c w) x
      · exact unchanged.trans ((G x a g h).trans (F x a a))
      · exact unchanged.trans (PreservingAdd.agree_digits s.ready.counters.scratch d.source
          (by rwa [len]))
    · exact PreservingAdd.agree_digits time (RegisterLoop.cleared_target _ _ _ _)
        (by rwa [len])
  have good : Valid c 6 w v := RegisterLoop.cleared_valid d.valid
    (Nat.lt_trans place.target place.home)
  refine ⟨v,true,?_,⟨RootLoop.ready_below s.ready good
    (fun x hx => frame x (.inl (by omega)) (.inl (by omega))),good,
    ts,d.tmpWidth,RegisterLoop.cleared_other place.tmpTarget d.tmpWidth d.tmp,value_eq⟩,frame⟩
  exact branch (fun _ => Control.branch (RegisterLoop.untilTrue
    (TimeBoundary.bodyCall 2 (5-timeSlot k) 1)) (fun _ =>
      RegisterLoop.untilTrue (InputLookup.step (5-timeSlot k)))) load
    (branch (fun _ => RegisterLoop.untilTrue (InputLookup.step (5-timeSlot k)))
      (quiet tr.execution) (quiet clear))

end ATL.Complexity.PairShift
