import ATL.Encoding.ListedLocalFrame

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost

open GameCost

def tokenJ (k p : Nat) (u : Word) : Job Nat :=
  match u with
  | false :: false :: false :: r =>
    let j := idx p r
    ⟨tagCost (payload 0 j.trace),j.work⟩
  | _ => free (token k p u)

theorem token_ok (k p : Nat) (u : Word) : Fits 2 (tokenJ k p u) (token k p u) := by
  unfold tokenJ
  split
  · rename_i r
    have h := idx_ok p r
    constructor
    · simp [token,h.erase]
    · simp only [token,tagCost,payload]
      have := h.budget
      omega
  · exact free_ok _

def tree (k p : Nat) : Nat → Nat → Word → Job Bool
  | _, 0, u => free (pureT u.isEmpty u)
  | 0, _+1, u => free (pureT false u)
  | t+1, m+1, u => bindJ (tokenJ k p u) fun a => tree k p t (m+a)

theorem tree_ok (k p t m : Nat) (u : Word) :
    Fits 2 (tree k p t m u) (syntaxT k p t m u) := by
  induction t generalizing m u with
  | zero => cases m <;> exact free_ok _
  | succ t ih =>
    cases m with
    | zero => exact free_ok _
    | succ m =>
      rw [tree,syntaxT]
      exact bind_ok (token_ok k p u) fun a v => ih (m+a) v

def queryJ (g : Frame) (u : Word) := tree g.players.val g.atoms.val (u.length / 3) 1 u

theorem query_cost (g : Frame) (u : Word) : Fits 2 (queryJ g u) (query g u) := tree_ok ..

structure Receipt where
  report : Report
  work : Work
  deriving Repr, DecidableEq

def Receipt.total (r : Receipt) := r.report.total + r.work.total

def executeJ (w : Word) : Receipt :=
  let j := frameJ w
  let t := j.trace
  match t.out.1 with
  | none => ⟨⟨.malformed,{ fields := t.out.2 },t.bits,t.slots⟩,j.work⟩
  | some (g,u) =>
    let q := queryJ g u
    let z := q.trace
    let fields := t.out.2 + z.out.2
    let a := if answer z.out then process g u fields
      else (.malformed, { fields, suffixCells := u.length+1 })
    ⟨⟨a.1,a.2,t.bits+z.bits,t.slots⟩,add j.work q.work⟩

theorem erase (w : Word) : (executeJ w).report = compile w := by
  simp only [executeJ,compile,(frame_ok w).erase,(query_cost _ _).erase]
  cases (front w).out.1 with
  | none => rfl
  | some v => cases v; rfl

theorem result (w : Word) : (executeJ w).report.result = run w := by
  rw [erase,result_eq]

theorem local_bound (w : Word) :
    (executeJ w).work.total ≤ 13 * (compile w).bits := by
  have h := (frame_ok w).budget
  simp only [executeJ,compile,(frame_ok w).erase]
  cases (front w).out.1 with
  | none => exact h
  | some v =>
    obtain ⟨g,u⟩ := v
    simp only [add_total]
    have := (query_cost g u).budget
    omega

theorem malformed_bound (w : Word) (bad : decode w = none) :
    (executeJ w).total ≤ 17*w.length+2 := by
  rw [Receipt.total,erase]
  have := local_bound w
  have := (bits_range w).2
  have := bad_total w bad
  omega

theorem arbitrary (w : Word) :
    (executeJ w).total ≤ 2^(4*w.length+6) + 14*w.length := by
  rw [Receipt.total,erase]
  have := local_bound w
  have := (bits_range w).2
  have := global w
  omega

end ATL.Encoding.Listed.Wire.Pull.Local
