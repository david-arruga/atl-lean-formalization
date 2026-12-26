import ATL.Satisfiability.TreeProbes

/-! Eager scans with the previous phase and the outer approximation
shared across all cells. Each explicit trial is counted, including
unsuccessful guesses and the direction probes of illegal guesses. -/
namespace ATL.AlternatingTree.Data
open Bill
variable {Q L : Type} {d : Nat} [DecidableEq Q] (D : Data L Q d)

def inner (xs : List (Cell Q)) : Nat → Bill (List (Cell Q))
  | 0 => collect D.domain fun c =>
    let t := D.trial xs c
    ⟨c.waitSet.isEmpty && t.out,t.probes⟩
  | k+1 => (inner xs k).bind fun previous =>
    let both := xs.filter (member previous)
    collect D.domain fun c => D.trial (if c.waitSet.isEmpty then xs else both) c

def outer : Nat → Bill (List (Cell Q))
  | 0 => ⟨D.domain,0⟩
  | k+1 => (outer k).bind fun xs =>
    let t := D.inner xs (3 ^ D.states.length)
    ⟨xs.filter (member t.out),t.probes⟩

def measured : Bill Bool :=
  let t := D.outer (3 ^ D.states.length)
  ⟨member t.out ⟨[D.start],[]⟩,t.probes⟩

theorem inner_out (xs : List (Cell Q)) (k : Nat) :
    (D.inner xs k).out = D.phases xs k := by
  induction k <;> simp only [inner,Bill.bind,phases,collect_out,trial_out, *]

theorem outer_out (k : Nat) : (D.outer k).out = D.rounds k := by
  induction k <;> simp only [outer,Bill.bind,rounds,inner_out, *]

theorem measured_out : D.measured.out = D.nonemptyB := by
  simp only [nonemptyB,measured,outer_out]

def perLayer (h l d : Nat) := 3 ^ h * perCell h l d

theorem layer_le (test : Cell Q → Bill Bool)
    (b : ∀ c ∈ D.domain, (test c).probes ≤ perCell D.states.length D.alphabet.length d) :
    (collect D.domain test).probes ≤ perLayer D.states.length D.alphabet.length d := by
  apply Nat.le_trans (collect_le _ _ _ b)
  apply Nat.mul_le_mul_right
  rw [← Cell.count]
  exact List.length_filter_le ..

theorem inner_le (xs : List (Cell Q)) (k : Nat) :
    (D.inner xs k).probes ≤ (k+1) * perLayer D.states.length D.alphabet.length d := by
  induction k with
  | zero =>
    rw [inner,Nat.one_mul]
    apply D.layer_le
    exact fun c m => D.trial_le xs c m
  | succ k ih =>
    rw [inner,Bill.bind,Nat.succ_mul]
    apply Nat.add_le_add ih
    apply D.layer_le
    intro c m
    exact D.trial_le _ c m

theorem outer_le (k : Nat) :
    (D.outer k).probes ≤ k * ((3 ^ D.states.length + 1) *
      perLayer D.states.length D.alphabet.length d) := by
  induction k with
  | zero => simp [outer]
  | succ k ih =>
    rw [outer,Bill.bind,Nat.succ_mul]
    exact Nat.add_le_add ih (D.inner_le _ _)

def budget (h l d : Nat) := 3 ^ h * ((3 ^ h + 1) * perLayer h l d)

theorem measured_le :
    D.measured.probes ≤ budget D.states.length D.alphabet.length d :=
  D.outer_le _

/-- All factors absorbed separately. The exponent is polynomial in the
state count, logarithmic alphabet bound and the number of directions. -/
def exponent (h a d : Nat) := 2*h + ((2*h+1) + (2*h + ((a + h * (d*h)) + (h+1+d))))

theorem exponential {h l a d : Nat} (b : l ≤ 2 ^ a) :
    budget h l d ≤ 2 ^ exponent h a d := by
  have cap : 3 ^ h ≤ 2 ^ (2*h) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have more : 3 ^ h + 1 ≤ 2 ^ (2*h+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (2*h)
    omega
  have bound : h+1+d ≤ 2 ^ (h+1+d) := Nat.le_of_lt (Nat.lt_two_pow_self)
  unfold budget perLayer perCell exponent
  rw [Nat.pow_add, Nat.pow_add (m := 2*h+1), Nat.pow_add (m := 2*h) (n := (a + h * (d*h)) + (h+1+d)),
    Nat.pow_add (m := a + h * (d*h)),Nat.pow_add (m := a)]
  exact Nat.mul_le_mul cap (Nat.mul_le_mul more (Nat.mul_le_mul cap
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ b) bound)))

end ATL.AlternatingTree.Data
