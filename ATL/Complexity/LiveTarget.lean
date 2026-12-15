import ATL.Complexity.OutputLoop
import ATL.Complexity.RootChoice

/-! Emit a field using the live root address, including preparation of the high part. -/
namespace ATL.Complexity.LiveTarget
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress RootSuccessors ClaimInit OutputLoop

variable {n a k c j : Nat} {w xs : Word} {t : Tape}

theorem scan_segment {h p l : Nat} {u : Tape} {emit : DigitScan.Rule}
    {x y : Fin 5} (i : Position w) (path : DigitScan.Path emit h x p t y l u xs) :
    Segment (DigitScan.scan emit) h (cell i x p t) (cell i y l u) xs := by
  induction path with
  | @step x y p l t u s a m o live read act pos write le =>
    refine Segment.step (o := o) ?_ le
    simp only [Transducer.tick,DigitScan.scan,cell,beq_iff_eq,live,if_false,read,act,shift,pos]
    rw [← write]
    rfl
  | join _ _ one two => exact one.join two

def scanner : Routine where
  n := 8
  runOn := PaddedIndex.scan.chain (pureFlag true).runOn
  exit b := rightLabel 5 ((pureFlag true).exit b)
  readFlag q := q == 7
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

theorem emit_index {Q : Nat} (v : Fin Q) (i : Position w) (s : Ready c k w t 0 j)
    (len : xs.length = widthAt c w) (val : value xs = PaddedIndex.marked v) :
    Call i (offset c 4 w) scanner (layout (offset c 3 w) xs t) t true (putIndex v []) := by
  have path := DigitScan.sweep PaddedIndex.rule (offset c 3 w) xs t
  rw [PaddedIndex.result_eq v val,DigitScan.zeros,len,← stride c 3 w,
    show layout (offset c 3 w) (List.replicate (widthAt c w) false) t = t from s.counters.scratch] at path
  have one := (scan_segment i path).transfer (chain_left PaddedIndex.scan (pureFlag true).runOn)
  have tail : Call i (offset c 4 w) (pureFlag true) t t true [] :=
    quiet (pure_exec true (Nat.le_refl _))
  have two := Segment.transfer tail (chain_right PaddedIndex.scan (pureFlag true).runOn)
  have total := one.join two
  rw [List.append_nil] at total
  exact total

def high (n a H : Nat) (yes : Bool) :=
  2^indexWidth (stateCount n a H) + if yes then Circular.width H * cellCount n a * H else 0

def copies (n a : Nat) (yes : Bool) := if yes then cellCount n a else 0

def extra (s : Fin (3+a)) (q : Fin n) (yes : Bool) :=
  if yes then 3 + ((1+n)*s.val + (1+q.val)) else 2

def accepts (D : Machine n a) (q : Fin n) := decide (D.answer q = some true)

theorem split_value {H : Nat} (D : Machine n a) (i : Circular.Index H)
    (s : Fin (3+a)) (q : Fin n) :
    let yes := accepts D q
    high n a H yes + copies n a yes * i.val + extra s q yes =
      PaddedIndex.marked (destination D i s q) := by
  intro yes
  rw [PaddedIndex.marked,destination_number]
  by_cases h : D.answer q = some true <;>
    simp only [yes,accepts,h,decide_true,decide_false,high,copies,extra,if_true,
      Bool.false_eq_true,if_false,Nat.zero_mul] <;> omega

def series {α : Type} (make : α → Routine) : List α → Routine
  | [] => pureFlag true
  | x::xs => Control.branch (make x) (fun ok => if ok then series make xs else pureFlag false)

/-- Only the finite menus are unrolled. -/
theorem series_run {home : Nat} {α : Type} (make : α → Routine) (out : α → Word) (l : List α)
    (one : ∀ x, Call (0 : Position w) home (make x) t t true (out x)) :
    Call (0 : Position w) home (series make l) t t true (l.flatMap out) := by
  induction l with
  | nil => exact quiet (pure_exec true (Nat.le_refl _))
  | cons x xs ih => exact branch (fun ok => if ok then series make xs else pureFlag false) (one x) ih

/-- Slot four carries the live address. The inner computations still return to
marker four. Marker five is home for the outer loop. -/
structure Bank (c k : Nat) (w : Word) (t : Tape) (j : Nat) : Prop where
  ready : Ready c k w t 0 0
  valid : Valid c 6 w t
  address : ∃ ds, ds.length = widthAt c w ∧ Stores t (offset c 4 w) ds ∧ value ds = j

def prepare (n a k : Nat) (yes : Bool) :=
  if yes then Control.branch (IndexMarker.program n a k) (fun _ => RootChoice.product n a k)
  else IndexMarker.program n a k

theorem prepared (yes : Bool) (s : Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (fit : high n a (deadline k w.length) yes < 2^widthAt c w) :
    ∃ ds f, ds.length = widthAt c w ∧ value ds = high n a (deadline k w.length) yes ∧
      StateCount.Run c (0 : Position w) (prepare n a k yes) t (layout (offset c 3 w) ds t) f := by
  obtain ⟨xs,len,val,one⟩ := IndexMarker.load 0 s cap
  cases yes with
  | false => exact ⟨xs,false,len,val,one⟩
  | true =>
    obtain ⟨ys,sz,v,two⟩ := RootChoice.product_run 0 s len cap (by rw [val]; exact fit)
    rw [val] at v
    exact ⟨ys,true,sz,v,Exec.branching (fun _ => RootChoice.product n a k) one two⟩

def finish (k : Nat) (s : Fin (3+a)) (q : Fin n) (yes : Bool) :=
  StateCount.affine 1 2 (5-timeSlot k) (copies n a yes) (extra s q yes)

/-- Slot four can also hold a linearized pair index. -/
def indexed (k m z : Nat) := StateCount.affine 1 2 (5-timeSlot k) m z

theorem indexed_run (bank : Bank c k w t j) (len : xs.length = widthAt c w) (m z : Nat)
    (fit : value xs + m * j + z < 2^widthAt c w) :
    ∃ ys f, ys.length = widthAt c w ∧ value ys = value xs + m * j + z ∧
      Exec (0 : Position w) (offset c 0 w) (offset c 5 w) (indexed k m z)
        (layout (offset c 3 w) xs t) (layout (offset c 3 w) ys t) f := by
  obtain ⟨ds,sz,addr,eq⟩ := bank.address
  have time := (positions k).1
  have p : PreservingAdd.Positions 6 4 3 (timeSlot k) 5 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,Nat.ne_of_lt time.tmpLeft,
      time.tmpTarget,Nat.lt_trans time.tmpLeft (by decide)⟩
  have F := RootTarget.frame bank.ready len
  have data : PreservingAdd.Triple c 6 4 3 (timeSlot k) w
      (layout (offset c 3 w) xs t) ds xs (Multiply.cleared c w) :=
    ⟨⟨bank.valid.replace ⟨3,by decide⟩ xs len,sz,len,
      F.other p.distinct p.distinct sz addr,stores_of_agreement _ _ _ t (fun _ _ _ => rfl)⟩,
      List.length_replicate,F.other p.tmpTarget p.tmpTarget List.length_replicate
        (RootTarget.zero_slot bank.ready.counters.timeData)⟩
  obtain ⟨u,ys,f,run,d,v,G⟩ := StateCount.affine_at 0 p data
    m z
    (by rwa [eq])
  rw [eq] at v
  rw [RootTarget.recover bank.ready d.targetWidth d.target
    (fun j h g => (G j h g).trans (F j h g))] at run
  exact ⟨ys,f,d.targetWidth,v,run⟩

theorem finish_run (D : Machine n a) (i : Circular.Index (deadline k w.length))
    (s : Fin (3+a)) (q : Fin n) (bank : Bank c k w t i.val)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (len : xs.length = widthAt c w)
    (val : value xs = high n a (deadline k w.length) (accepts D q)) :
    ∃ ys f, ys.length = widthAt c w ∧ value ys = PaddedIndex.marked (destination D i s q) ∧
      Exec (0 : Position w) (offset c 0 w) (offset c 5 w) (finish k s q (accepts D q))
        (layout (offset c 3 w) xs t) (layout (offset c 3 w) ys t) f := by
  obtain ⟨ys,f,sz,v,run⟩ := indexed_run bank len (copies n a (accepts D q))
    (extra s q (accepts D q)) (by rw [val,split_value]; exact IndexMarker.marked_fit cap _)
  rw [val,split_value] at v
  exact ⟨ys,f,sz,v,run⟩

def field (D : Machine n a) (k : Nat) (s : Fin (3+a)) (q : Fin n) :=
  Control.branch (prepare n a k (accepts D q)).farther (fun _ =>
    Control.branch (finish k s q (accepts D q)) (fun _ => scanner.farther))

theorem field_run (D : Machine n a) (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (i : Circular.Index (deadline k w.length)) (bank : Bank c k w t i.val)
    (s : Fin (3+a)) (q : Fin n) :
    Call (0 : Position w) (offset c 5 w) (field D k s q) t t true
      (putIndex (destination D i s q) []) := by
  have fit := IndexMarker.marked_fit cap (destination D i s q)
  rw [← split_value] at fit
  obtain ⟨ds,f,len,val,one⟩ := prepared (accepts D q) bank.ready cap (by omega)
  obtain ⟨ys,g,sz,v,two⟩ := finish_run D i s q bank cap len val
  have three := emit_index _ 0 bank.ready sz v
  have home := bank.valid.neighbours 4 (by decide)
  have left := farther home ((bank.valid.replace ⟨3,by decide⟩ ds len).neighbours 4
    (by decide)) (quiet one)
  have right := farther ((bank.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4
    (by decide)) home three
  exact branch (fun _ => Control.branch (finish k s q (accepts D q)) (fun _ => scanner.farther))
    left (branch (fun _ => scanner.farther) (quiet two) right)

def group (D : Machine n a) (k : Nat) :=
  series (fun s => series (field D k s) (List.finRange n)) (List.finRange (3+a))

def groupBits (D : Machine n a) {H : Nat} (i : Circular.Index H) :=
  (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).flatMap fun q => putIndex (destination D i s q) []

theorem group_run (D : Machine n a)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (i : Circular.Index (deadline k w.length)) (bank : Bank c k w t i.val) :
    Call (0 : Position w) (offset c 5 w) (group D k) t t true (groupBits D i) := by
  unfold group groupBits
  apply series_run
  intro s
  exact series_run _ _ _ (field_run D cap i bank s)

end ATL.Complexity.LiveTarget
