import ATL.Complexity.RegionCharge

/-! A finite instruction set. Code is indexed only by the control
label. A memory instruction transfers one word. Binary operations
read two registers and have a fixed destination and successor.
The bound is inclusive and applies also to loaded data. -/
namespace ATL.Complexity.WordISA
open IndexMemory WordPath

inductive Reg where
  | i | j | u | v | h | src | dst

structure File where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  h : Nat
  src : Nat
  dst : Nat

def zero : File := ⟨0,0,0,0,0,0,0⟩

def File.get (f : File) : Reg → Nat
  | .i => f.i
  | .j => f.j
  | .u => f.u
  | .v => f.v
  | .h => f.h
  | .src => f.src
  | .dst => f.dst

def File.set (f : File) (r : Reg) (x : Nat) :=
  match r with
  | .i => {f with i := x}
  | .j => {f with j := x}
  | .u => {f with u := x}
  | .v => {f with v := x}
  | .h => {f with h := x}
  | .src => {f with src := x}
  | .dst => {f with dst := x}

structure Args where
  n : Nat
  e : Nat
  q : Nat
  top : Nat
  row : Nat

inductive Arg where
  | reg (r : Reg)
  | n | e | q | top | row | zero | one

def val (a : Args) (f : File) : Arg → Nat
  | .reg r => f.get r
  | .n => a.n
  | .e => a.e
  | .q => a.q
  | .top => a.top
  | .row => a.row
  | .zero => 0
  | .one => 1

structure Mem where
  input : IndexKernel.Input
  rows : Rows
  ids : Bank
  bits : Bank
  tmp : Bank

inductive Port where
  | key | value | head | degree | link | item | ids | bits | tmp

def Mem.bank (m : Mem) : Port → Bank
  | .key => m.input.keys
  | .value => m.input.values
  | .head => m.rows.head
  | .degree => m.rows.degree
  | .link => m.rows.link
  | .item => m.rows.item
  | .ids => m.ids
  | .bits => m.bits
  | .tmp => m.tmp

def Mem.store (m : Mem) (p : Port) (j x : Nat) :=
  let b := put (m.bank p) j x
  match p with
  | .key => {m with input.keys := b}
  | .value => {m with input.values := b}
  | .head => {m with rows.head := b}
  | .degree => {m with rows.degree := b}
  | .link => {m with rows.link := b}
  | .item => {m with rows.item := b}
  | .ids => {m with ids := b}
  | .bits => {m with bits := b}
  | .tmp => {m with tmp := b}

inductive Op where
  | add | sub | mul | both | either

def eval : Op → Nat → Nat → Nat
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .both, x, y => (x == 1 && y == 1).toNat
  | .either, x, y => (x == 1 || y == 1).toNat

inductive Ins (α : Type) where
  | jump (next : α)
  | lt (x y : Arg) (yes no : α)
  | calc (r : Reg) (op : Op) (x y : Arg) (next : α)
  | load (r : Reg) (p : Port) (j : Arg) (next : α)
  | save (p : Port) (j x : Arg) (next : α)
  | stop

structure State (α : Type) where
  pc : α
  f : File
  m : Mem

variable {α : Type} (a : Args) (code : α → Ins α)

def tick (s : State α) : State α :=
  let v := val a s.f
  match code s.pc with
  | .jump n => ⟨n,s.f,s.m⟩
  | .lt x y t e => ⟨if v x < v y then t else e,s.f,s.m⟩
  | .calc r o x y n => ⟨n,s.f.set r (eval o (v x) (v y)),s.m⟩
  | .load r p j n => ⟨n,s.f.set r (s.m.bank p (v j)),s.m⟩
  | .save p j x n => ⟨n,s.f,s.m.store p (v j) (v x)⟩
  | .stop => s

def legal (B : Nat) (s : State α) : Prop :=
  let v := val a s.f
  match code s.pc with
  | .jump _ => True
  | .lt x y _ _ => v x ≤ B ∧ v y ≤ B
  | .calc _ o x y _ => v x ≤ B ∧ v y ≤ B ∧ eval o (v x) (v y) ≤ B
  | .load _ p j _ => v j ≤ B ∧ s.m.bank p (v j) ≤ B
  | .save _ j x _ => v j ≤ B ∧ v x ≤ B
  | .stop => False

def machine : Machine (State α) := ⟨tick a code,legal a code,fun s =>
  match code s.pc with
  | .stop => true
  | _ => false⟩

def Fits (B : Nat) (f : File) := ∀ idx, f.get idx ≤ B

theorem update {B : Nat} {f : File} (h : Fits B f) (r : Reg) (x : Nat) (e : x ≤ B) :
    Fits B (f.set r x) := by
  intro idx
  have := h idx
  cases r <;> cases idx <;> first | exact e | exact this

theorem registers {B d : Nat} {s t : State α} (p : Path (machine a code) B s d t)
    (h : Fits B s.f) : Fits B t.f := by
  induction p with
  | refl => exact h
  | @step s t n _ ok _ ih =>
    apply ih
    simp only [machine,legal,tick] at ok ⊢
    cases e : code s.pc <;> rw [e] at ok <;> first | exact h | exact update h _ _ ok.2.2 | exact update h _ _ ok.2

end ATL.Complexity.WordISA
