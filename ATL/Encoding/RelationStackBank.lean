import ATL.Encoding.RelationStackTime
import ATL.Encoding.RelationDriver

/-! Connect the fifteen physical stack fields to fixed finite lanes.
One final sweep reads the selected answer from top cells. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward Stack
variable {A Q : Type}

abbrev Port := Fin 15

def pack (s : Bank A) (i : Port) : A :=
  match i.val with
  | 0 => s.menu
  | 1 => s.left
  | 2 => s.right
  | 3 => s.width
  | 4 => s.spent
  | 5 => s.player
  | 6 => s.usedPlayer
  | 7 => s.action
  | 8 => s.usedAction
  | 9 => s.size
  | 10 => s.pending
  | 11 => s.bits
  | 12 => s.dst
  | 13 => s.hits
  | _ => s.out

def unpack (f : Port → A) : Bank A :=
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14⟩

theorem unpack_pack (s : Bank A) : unpack (pack s) = s := rfl

theorem pack_unpack (f : Port → A) : pack (unpack f) = f := by
  funext i
  obtain ⟨i,h⟩ := i
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tops (s : Bank Word) : unpack (column (pack s) 0) = Stack.top s := by
  have zero (w : Word) : w[0]? = w.head? := by cases w <;> rfl
  simp only [unpack,column,zero]
  rfl

def actions (ops : Bank Op) : Plan Port := fun i => (some i,pack ops i)

theorem actions_eq (ops : Bank Op) (s : Bank Word) :
    apply (actions ops) (pack s) = pack (applyOps s ops) := by
  rw [← pack_unpack (apply _ _)]
  rfl

def identityPlan : Plan Port := fun i => (some i,.keep)

variable (P : Local.Program Q) (verdict : Bank (Option Bool) → Bool)

def startBank (w : Word) : Bank Word := { uniform [] with menu := w }

def localCode (start : Q) : Controller (Q ⊕ Bool) Port where
  start := .inl start
  input b i := if i.val = 0 then some b else none
  answer
    | .inl _ => none
    | .inr b => some b
  rule
    | .inl q,v =>
      if P.final q then (.inr (verdict (unpack v)),identityPlan) else
        let z := P.rule q (unpack v)
        (.inl z.1,actions z.2)
    | .inr b,_ => (.inr b,identityPlan)

theorem aligned (start : Q) : Aligned (localCode P verdict start) := by
  intro i
  by_cases e : i = 0
  · right; simp [localCode,e]
  · left; simp [localCode,e]

theorem start_eq (start : Q) (w : Word) :
    initialData (localCode P verdict start) w = pack (startBank w) := by
  rw [← pack_unpack (initialData _ _)]
  congr 1
  simp [unpack,initialData,localCode,startBank,uniform]

theorem local_first (start : Q) (x : Local.State Q) (d : Nat)
    (last : P.final (Local.run P d x).pc = true)
    (live : ∀ j, j < d → P.final (Local.run P j x).pc = false) :
    First (localCode P verdict start) (.inl x.pc) (pack x.data) (d+1)
      (verdict (Stack.top (Local.run P d x).data)) := by
  induction d generalizing x with
  | zero =>
    change P.final x.pc = true at last
    refine .more rfl ?_
    apply First.stop
    simp [localCode,tops,last,Local.run]
  | succ d ih =>
    have active : P.final x.pc = false := live 0 (by omega)
    have rest := ih (Local.step P x) last (fun j h => live (j+1) (by omega))
    refine .more rfl ?_
    simp only [localCode,tops,active,Bool.false_eq_true,if_false,actions_eq,Local.run,
      Local.step] at rest ⊢
    exact rest

open VM Physical

theorem duration {x : Local.State Q} {t : Nat} {y : Local.System Q}
    (h : (Driver.localTape P).First (Local.install x) t y) :
    t = 2*(t/2) ∧ y = Local.install (Local.run P (t/2) x) ∧
      P.final (Local.run P (t/2) x).pc = true ∧
      ∀ j, j < t/2 → P.final (Local.run P j x).pc = false := by
  have observed (j : Nat) :
      (Driver.localTape P).stopped ((Driver.localTape P).run j (Local.install x)) =
        P.final (Local.run P (j/2) x).pc := by
    rw [Driver.localRun]
    exact Local.observation P x j
  have stop := h.stop
  rw [← h.eq,observed] at stop
  have eq : t = 2*(t/2) := by
    apply Classical.byContradiction
    intro ne
    have e := h.live (2*(t/2)) (by omega)
    rw [observed,show 2*(t/2)/2 = t/2 by omega,stop] at e
    contradiction
  refine ⟨eq,?_,stop,?_⟩
  · rw [← h.eq,Driver.localRun]
    exact (congrArg (fun j => Local.after P j (Local.install x)) eq).trans
      (Local.simulation P x (t/2))
  · intro j lt
    have e := h.live (2*j) (by omega)
    rwa [observed,show 2*j/2 = j by omega] at e

theorem physical_first {x : Local.State Q} {t : Nat} {y : Local.System Q}
    (h : (Driver.localTape P).First (Local.install x) t y) :
    First (localCode P verdict x.pc) (.inl x.pc) (pack x.data) (t/2+1)
      (verdict (readAll y.tapes)) := by
  obtain ⟨_,eq,stop,live⟩ := duration P h
  rw [eq,Local.install]
  simp only [read_place]
  exact local_first P verdict x.pc x (t/2) stop live

variable {q : Nat}

def compile (start : Q) (pc : Numbering Q q) :=
  machine (localCode P verdict start) (pc.sum bitCode) (Numbering.fin 15)

theorem first_halt (start : Q) (pc : Numbering Q q) {w : Word} {t : Nat} {y : Local.System Q}
    (h : (Driver.localTape P).First (Local.install ⟨start,startBank w⟩) t y) :
    (compile P verdict start pc).FirstHalt w (DoubleSweep.cost w.length (t/2+1))
      (verdict (readAll y.tapes)) := by
  apply halt _ _ _ (aligned P verdict start)
  rw [start_eq]
  exact physical_first P verdict h

theorem inP (start : Q) (pc : Numbering Q q) (L : Language) (k : Nat)
    (dec : ∀ w : Word, ∃ t ≤ (w.length+2)^k, ∃ y,
      (Driver.localTape P).First (Local.install ⟨start,startBank w⟩) t y ∧
        (verdict (readAll y.tapes) = true ↔ L w)) : InP L := by
  apply membership _ (aligned P verdict start) L k _ (pc.sum bitCode) (Numbering.fin 15)
  intro w
  obtain ⟨t,le,y,h,ok⟩ := dec w
  have pos := Nat.pow_pos (n := k) (show 0 < w.length+2 by omega)
  rw [start_eq]
  exact ⟨t/2+1,by omega,_,physical_first P verdict h,ok⟩

end ATL.Encoding.Listed.Relation.StackSweep
