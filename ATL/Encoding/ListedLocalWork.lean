import ATL.Encoding.ListedArithmeticIndex

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost

/-- Extra list-cell events. Packed directory entries already occur in Report.slots. -/
structure Work where
  copies : Nat := 0
  indexCells : Nat := 0
  lengths : Nat := 0
  staged : Nat := 0
  conses : Nat := 0
  labelSlots : Nat := 0
  deriving Repr, DecidableEq

def Work.total (x : Work) :=
  x.copies + x.indexCells + x.lengths + x.staged + x.conses + x.labelSlots

def add (x y : Work) : Work :=
  ⟨x.copies+y.copies,x.indexCells+y.indexCells,x.lengths+y.lengths,
   x.staged+y.staged,x.conses+y.conses,x.labelSlots+y.labelSlots⟩

theorem add_total (x y : Work) : (add x y).total = x.total + y.total := by
  simp only [Work.total,add]
  omega

structure Job (α : Type) where
  trace : Trace α
  work : Work

variable {α β : Type}

def free (t : Trace α) : Job α := ⟨t,{}⟩

def bindJ (x : Job α) (f : α → Word → Job β) : Job β :=
  match x.trace.out.1 with
  | none => ⟨⟨(none,x.trace.out.2),x.trace.bits,x.trace.slots⟩,x.work⟩
  | some (a,r) =>
    let y := f a r
    ⟨⟨(y.trace.out.1,x.trace.out.2+y.trace.out.2),x.trace.bits+y.trace.bits,
      x.trace.slots+y.trace.slots⟩,add x.work y.work⟩

structure Fits (d : Nat) (x : Job α) (t : Trace α) : Prop where
  erase : x.trace = t
  budget : x.work.total ≤ d*t.bits

variable {d e : Nat} {x : Job α} {t : Trace α}

theorem free_ok (u : Trace α) : Fits d (free u) u := ⟨rfl,Nat.zero_le _⟩

theorem widen (h : Fits d x t) (le : d ≤ e) : Fits e x t :=
  ⟨h.erase,Nat.le_trans h.budget (Nat.mul_le_mul_right _ le)⟩

theorem bind_ok {f : α → Word → Job β} {g : α → Word → Trace β}
    (h : Fits d x t) (k : ∀ a r, Fits d (f a r) (g a r)) :
    Fits d (bindJ x f) (seqT t g) := by
  obtain ⟨rfl,bd⟩ := h
  cases eq : x.trace.out.1 with
  | none => constructor <;> simp [bindJ,seqT,eq,bd]
  | some v =>
    obtain ⟨a,r⟩ := v
    have j := k a r
    constructor
    · simp [bindJ,seqT,eq,j.erase]
    · simp only [bindJ,seqT,eq,add_total,Nat.mul_add]
      exact Nat.add_le_add bd j.budget

/-- A short cut fails before any cons on the return path.
A complete prefix is copied and inspected even for an unused index code. -/
def prefixWork (labels : Bool) (n : Nat) (u : Word) : Job Word :=
  let t := cut n u
  let m := if t.out.1.isSome then n else 0
  ⟨t,if labels then { copies := m, lengths := m, labelSlots := m }
     else { copies := m, indexCells := m }⟩

theorem prefix_exact (b : Bool) (n : Nat) (u : Word) :
    (prefixWork b n u).work.total =
      if n ≤ u.length then (if b then 3 else 2)*n else 0 := by
  by_cases h : n ≤ u.length <;> cases b <;> simp [prefixWork,cut_spec,h,Work.total] <;> omega

def fixedJ (b : Bool) (n : Nat) (f : Word → Option α) (u : Word) : Job α :=
  let j := prefixWork b n u
  ⟨⟨(j.trace.out.1.bind (fun v => (f v.1).map fun a => (a,v.2)),1),j.trace.bits,0⟩,j.work⟩

theorem fixed_ok (b : Bool) (n : Nat) (f : Word → Option α) (u : Word) :
    Fits (if b then 3 else 2) (fixedJ b n f u) (fixed n f u) := by
  refine ⟨rfl,?_⟩
  simp only [fixedJ,prefix_exact,fixed,cut_spec]
  split
  · rename_i h; simp [Nat.min_eq_left h]
  · exact Nat.zero_le _

def idx (q : Nat) (w : Word) : Job (Fin q) :=
  let j := prefixWork false (indexWidth q) w
  let out := match h : j.trace.out.1 with
    | none => none
    | some (u,r) =>
      (Arithmetic.finishCopy q u (Arithmetic.cut_size _ _ _ _ h)).map fun i => (i,r)
  ⟨⟨(out,1),j.trace.bits,0⟩,j.work⟩

theorem idx_read (q : Nat) (w : Word) : (idx q w).trace.out.1 = readIndex q w :=
  Arithmetic.read_eq q w

def label (p : Nat) := fixedJ true p (fun u => if h : u.length = p then
    some (⟨u.toArray,by simp [h]⟩ : Vector Bool p) else none)

theorem idx_ok (q : Nat) (u : Word) : Fits 2 (idx q u) (dest q u) := by
  constructor
  · have h := (dest_ok q u).erase
    have e : (idx q u).trace.out = (dest q u).out := by
      rw [h]
      exact Prod.ext (idx_read q u) rfl
    exact congrArg (fun x => Trace.mk x (cut (indexWidth q) u).bits 0) e
  · exact (fixed_ok false (indexWidth q) (fun v => (readIndex q v).map Prod.fst) u).budget

theorem label_ok (p : Nat) (u : Word) : Fits 3 (label p u) (labels p u) :=
  fixed_ok true ..

theorem index_cost (q : Nat) (u : Word) :
    (idx q u).work.total = if indexWidth q ≤ u.length then 2*indexWidth q else 0 :=
  prefix_exact false _ _

end ATL.Encoding.Listed.Wire.Pull.Local
