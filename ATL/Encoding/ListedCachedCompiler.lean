import ATL.Encoding.ListedCachedFrame

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

open GameCost

def execute (w : Word) : Receipt × Nat :=
  let prepared := prepareFrame w
  let j := prepared.1
  let t := j.trace
  let out : Receipt := match t.out.1 with
    | none => ⟨⟨.malformed,{ fields := t.out.2 },t.bits,t.slots⟩,j.work⟩
    | some (g,u) =>
      let q := treeUsing (cached g.atoms) g.game.players.val (u.length / 3) 1 u
      let z := q.trace
      let fields := t.out.2 + z.out.2
      let a := if answer z.out then process g.game u fields
        else (.malformed, { fields, suffixCells := u.length+1 })
      ⟨⟨a.1,a.2,t.bits+z.bits,t.slots⟩,add j.work q.work⟩
  (out,prepared.2)

theorem receipt_eq (w : Word) : (execute w).1 = executeJ w := by
  simp only [execute,executeJ,← frame_eq w,project]
  cases (prepareFrame w).1.trace.out.1 with
  | none => rfl
  | some v =>
    obtain ⟨g,u⟩ := v
    simp only [Option.map_some,tree_eq]
    rfl

theorem result_eq (w : Word) : (execute w).1.report.result = run w :=
  by rw [receipt_eq,Local.result]

theorem extra_bound (w : Word) : (execute w).2 ≤ 4*w.length := frame_extra w

def total (w : Word) :=
  let t := execute w
  Arithmetic.budget w.length t.1 + t.2

theorem malformed (w : Word) (bad : decode w = none) :
    total w ≤ (6*indexWidth w.length+30)*w.length + 2 := by
  simp only [total,receipt_eq]
  have h := Arithmetic.malformed w bad
  have := extra_bound w
  rw [Nat.add_mul] at h ⊢
  omega

theorem all_inputs (w : Word) :
    total w ≤ 2^(4*w.length+6) + (6*indexWidth w.length+27)*w.length := by
  simp only [total,receipt_eq]
  have h := Arithmetic.all_words w
  have := extra_bound w
  rw [Nat.add_mul] at h ⊢
  omega

end ATL.Encoding.Listed.Wire.Pull.Header
