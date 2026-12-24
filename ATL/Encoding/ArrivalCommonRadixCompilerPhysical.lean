import ATL.Encoding.ArrivalCommonRadixCompilerHalt

/-! Thirty simultaneous binary tapes with blank. A commit remembers only
one command per tape and the next finite control state. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open Physical Stack Pipeline.Finite
open Engine (Deck issue)

inductive Phase where
  | fetch (q : PC)
  | commit (q : PC) (z : Deck Op)
  deriving Repr, DecidableEq

structure System where
  phase : Phase
  work : Feed.Aux Tape
  tapes : RowMachine.Deck Tape

def halted : Phase → Bool
  | .fetch q => q == .done
  | .commit .. => false

def pulse (m : System) : System :=
  let h := Feed.map Physical.scan m.work
  let d := RowMachine.map Physical.scan m.tapes
  match m.phase with
  | .fetch q =>
    if q == .done then m else
      let z := rule q ⟨h,d⟩
      ⟨.commit z.1 z.2,Feed.zip Physical.move m.work (Feed.zip beginOp z.2.aux h),
        RowMachine.zip Physical.move m.tapes (RowMachine.zip beginOp z.2.data d)⟩
  | .commit q z =>
    ⟨.fetch q,Feed.zip Physical.move m.work (Feed.zip endOp z.aux h),
      RowMachine.zip Physical.move m.tapes (RowMachine.zip endOp z.data d)⟩

def install (x : State) : System :=
  ⟨.fetch x.pc,Feed.map place x.store.aux,RowMachine.map place x.store.data⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.pc = .done
  · have g : step x = x := fixed h 1
    rw [g]
    simp [pulse,install,h]
  · let z := rule x.pc (Engine.read x.store)
    have g := Feed.parallel x.store.aux z.2.aux
    have e := RowMachine.parallel x.store.data z.2.data
    dsimp only [z,Engine.read] at g e
    rw [Feed.read_place] at g
    rw [RowMachine.read_place] at e
    simp only [pulse,install,beq_iff_eq,h,if_false,Feed.read_place,RowMachine.read_place,
      step,Engine.read,issue,g,e]

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (m : State) (n : Nat) :
    after (2*n) (install m) = install (run n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem successor (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (m : State) :
    halted (pulse (install m)).phase = halted (install m).phase := by
  simp only [pulse,install]
  split
  · rfl
  · rename_i h
    exact (Bool.eq_false_iff.mpr h).symm

theorem observation (m : State) (n : Nat) :
    halted (after n (install m)).phase = true ↔ (run (n/2) m).pc = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [successor,even,odd]; simp [halted,install]

noncomputable instance : Cover Phase where
  all := Cover.all.map Phase.fetch ++
    applyAll (Cover.all.map Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)


theorem finite : ∃ phases : List Phase, ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

variable (g : Bare.Game) (u : Word)

theorem physical :
    let a := install (boot (Bare.bits g ++ u))
    let t := 2*steps g
    after t a = install (result u g) ∧
    ∀ j, halted (after j a).phase = true ↔ t ≤ j := by
  dsimp only
  constructor
  · rw [even,(complete u g).1]
  · intro j
    rw [observation,(complete u g).2]
    omega

def observed := after (2*steps g) (install (boot (Bare.bits g ++ u)))

theorem tapes (v r : Word) :
    ((observed g u).tapes.core.out = Physical.place v ∧
      (observed g u).work.input = Physical.place r) ↔
      v = encode (compact g) ∧ r = u := by
  rw [observed,(physical g u).1]
  change (Physical.place (encode (compact g)) = Physical.place v ∧
    Physical.place u = Physical.place r) ↔ _
  constructor
  · exact fun ⟨a,b⟩ => ⟨Physical.injective a.symm,Physical.injective b.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem readback (v r : Word) (out : (observed g u).tapes.core.out = Physical.place v)
    (tail : (observed g u).work.input = Physical.place r) :
    Common.read (v ++ r) = some (compact g,u) ∧
    Restricted.write (Bare.bits g ++ u) = some (v,r) := by
  obtain ⟨e,h⟩ := (tapes g u v r).mp ⟨out,tail⟩
  subst v r
  exact ⟨(Common.read_iff ..).mpr rfl,write_eq g u⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
