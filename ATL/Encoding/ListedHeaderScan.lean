import ATL.Encoding.ListedHeaderWidth

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

structure Scan where
  n : Nat := 0
  counter : Counter := {}
  prev : Word := []
  rest : Option Word := none
  deriving Repr, DecidableEq

/-- Count on return, even if the unary terminator was absent. -/
def scan : Word → Scan
  | [] => {}
  | false :: r => { rest := some r }
  | true :: r =>
    let s := scan r
    ⟨s.n+1,advance s.counter,s.counter.digits,s.rest⟩

theorem scan_build (w : Word) :
    (scan w).counter = build (scan w).n ∧
    (scan w).prev = (build ((scan w).n-1)).digits := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b
    · exact ⟨rfl,rfl⟩
    · simp [scan,build,ih.1]

def Scan.bits (s : Scan) := s.n + s.rest.isSome.toNat

theorem scan_unary (w : Word) :
    unary w = ⟨((scan w).rest.map (fun r => ((scan w).n,r)),1),(scan w).bits,0⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · simp only [unary,ih,scan,Scan.bits]
      cases (scan w).rest <;> simp <;> omega

theorem scan_suffix (n : Nat) (r : Word) :
    scan (putHeader n r) = ⟨n,build n,(build (n-1)).digits,some r⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [putHeader,scan,ih,build]

theorem unterminated (n : Nat) :
    scan (List.replicate n true) = ⟨n,build n,(build (n-1)).digits,none⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,scan,ih,build]

def Scan.out (s : Scan) : Option (Block.Positive × Word) :=
  s.rest.bind fun r => if h : 0 < s.n then some (⟨s.n,h⟩,r) else none

def Scan.trace (s : Scan) : Trace Block.Positive := ⟨(s.out,1),s.bits,0⟩

theorem trace_eq (w : Word) : (scan w).trace = positive w := by
  rw [positive,scan_unary]
  unfold Scan.trace Scan.out
  cases (scan w).rest <;> rfl

theorem consumed (w : Word) : (scan w).bits ≤ w.length := by
  have h := (positive_ok w).reads
  rw [← trace_eq] at h
  exact h

theorem carry_total (w : Word) :
    (scan w).counter.visits + ones (scan w).counter.digits = 2*(scan w).n := by
  rw [(scan_build w).1,visits_exact]

theorem scan_cache (w : Word) :
    (pad (scan w).prev).length = indexWidth (scan w).n ∧
    pad (scan w).prev = limit (scan w).n := by
  rw [(scan_build w).2]
  exact ⟨width_eq _,limit_eq _⟩

/-- Extra events only. Pulled bits and field attempts already belong to
the base report. Keep one natural successor per leading one visible. -/
def Scan.extra (s : Scan) : Nat :=
  s.n + s.counter.visits + if s.out.isSome then (pad s.prev).length else 0

theorem extra_le (w : Word) : (scan w).extra ≤ 4*(scan w).bits := by
  have h := carry_total w
  have le := size_build ((scan w).n-1)
  rw [Scan.extra,Scan.bits]
  split
  · rename_i e
    have pos : 0 < (scan w).n := by
      unfold Scan.out at e
      by_cases good : 0 < (scan w).n
      · exact good
      · simp [good] at e
    rw [pad_length,(scan_build w).2]
    omega
  · omega

theorem missing_cost (n : Nat) :
    let s := scan (List.replicate n true)
    s.out = none ∧ s.bits = n ∧ s.extra + ones s.counter.digits = 3*n := by
  rw [unterminated]
  simp [Scan.out,Scan.bits,Scan.extra]
  have := visits_exact n
  omega

end ATL.Encoding.Listed.Wire.Pull.Header
