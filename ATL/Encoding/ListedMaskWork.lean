import ATL.Encoding.ListedPullBudget

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

open GameCost

/-! Compare the source-list traversals in the length guard of RowScan.mask
with the bounded mask reader. The count excludes the initial fuel pass,
the drop operation and every non-mask field. -/

def guardMask (k d : Nat) (u : Word) : Option (Nat × Word) × Nat :=
  let n := u.length
  (if k ≤ n then some (d,u.drop k) else none,n)

def oldToken (k p : Nat) (u : Word) : Option (Nat × Word) × Nat :=
  match u with
  | false :: true :: true :: r | true :: false :: false :: r => guardMask k 1 r
  | true :: false :: true :: r => guardMask k 2 r
  | _ => (TreeScan.token k p u,0)

theorem old_token_eq (k p : Nat) (u : Word) :
    (oldToken k p u).1 = TreeScan.token k p u := by
  unfold oldToken
  split <;> first | rfl | simp [guardMask,TreeScan.token,RowScan.mask] <;> split <;> rfl

def legacy (k p : Nat) : Nat → Nat → Word → Run Bool × Nat
  | _, 0, u => (success u.isEmpty u,0)
  | 0, _+1, u => (success false u,0)
  | t+1, m+1, u =>
    let a := oldToken k p u
    match a.1 with
    | none => ((none,1),a.2)
    | some (d,r) =>
      let b := legacy k p t (m+d) r
      ((b.1.1,1+b.1.2),a.2+b.2)

theorem legacy_eq (k p t m : Nat) (u : Word) :
    (legacy k p t m u).1 = syntaxPass k p t m u := by
  induction t generalizing m u with
  | zero => cases m <;> rfl
  | succ t ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [legacy,syntaxPass,old_token_eq,step,attempt]
      cases TreeScan.token k p u with
      | none => rfl
      | some v => cases v; simp only [ih]

def nested : Nat → InputFormula 1 1
  | 0 => .atom 0
  | n+1 => .always #v[true] (nested n)

def chain (n : Nat) := putTree (nested n) []

theorem chain_step (n : Nat) :
    chain (n+1) = true :: false :: false :: true :: chain n := by
  rw [chain,nested,putTree]
  rfl

theorem chain_size (n : Nat) : (chain n).length = 4*n+4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain_step]; simp only [List.length_cons]; omega

theorem chain_guard (n t : Nat) (fuel : n < t) :
    (legacy 1 1 t 1 (chain n)).2 = 2*n*n + 3*n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => omega
    | succ t => cases t <;> rfl
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [chain_step]
      change (true :: chain n).length + (legacy 1 1 t 1 (chain n)).2 = _
      rw [List.length_cons,chain_size,ih t (by omega)]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega

theorem separation (n : Nat) :
    let u := chain n
    let t := u.length / 3
    let a := legacy 1 1 t 1 u
    let b := syntaxT 1 1 t 1 u
    a.1 = b.out ∧ answer b.out = true ∧ a.2 = 2*n*n + 3*n ∧ b.bits = 4*n+4 := by
  dsimp only
  have h := syntax_ok 1 1 ((chain n).length / 3) 1 (chain n)
  have yes : answer (syntaxPass 1 1 ((chain n).length / 3) 1 (chain n)) = true := by
    rw [syntax_eq]
    apply (TreeScan.valid_iff ..).mpr
    exact ⟨nested n,rfl⟩
  refine ⟨(legacy_eq ..).trans h.erase.symm,(congrArg answer h.erase).trans yes,chain_guard n _ ?_,?_⟩
  · rw [chain_size]; omega
  · have eq := h.exactBits true [] (syntax_end _ _ _ _ _ yes)
    exact eq.trans (chain_size n)

end ATL.Encoding.Listed.Wire.Pull
