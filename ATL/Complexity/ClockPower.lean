import ATL.Complexity.ClockBase

/-! Compute the polynomial time budget for the fixed reachability reduction. -/
namespace ATL.Complexity.ClockPower
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open Multiply (cleared)
open ClaimGame.Stream (ceiling deadline)

def odd : Nat → Bool
  | 0 => false
  | e+1 => !(odd e)

def slot (b : Bool) : Nat := if b then 2 else 1

def factor (b : Bool) := Multiply.program (4-slot b) 4 (4-slot (!b)) 1

theorem positions (b : Bool) : Multiply.Positions 5 (slot b) 0 (slot (!b)) 3 4 := by
  cases b <;> exact
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩

/-- Only the exponent determines the sequence of calls in finite control. -/
def states (c : Nat) : Nat → Nat
  | 0 => Adjacent.states c 4 + (ClockBase.loader 4).n + (call true 3).n
  | e+1 => states c e + (factor (odd e)).n

def machine (c : Nat) : (e : Nat) → Transducer (states c e) 1
  | 0 => (ClockBase.machine c 0 4).chain (call true 3).runOn
  | e+1 => (machine c e).chain (factor (odd e)).runOn

variable {c e : Nat} {w : List Bool} {t : Tape}

def LengthIntact (w : List Bool) (t : Tape) :=
  ∀ x, x < LengthNavigation.boundary w →
    t x = ScratchBlock.source (LengthRegister.bits w.length) x

/-- Slot zero keeps the base, slots one and two alternate, slot three
is cleared after each product, and slot four provides the home marker. -/
structure Ready (c e : Nat) (w : List Bool) (t : Tape) : Prop where
  length_cells : LengthIntact w t
  registers : ∃ xs ys, Multiply.State c 5 (slot (odd e)) 0 (slot (!(odd e))) 3 w t
    xs ys (cleared c w) ∧ value xs = (w.length+2)^e ∧ value ys = w.length+2

private theorem early {x : Nat} (hx : x < LengthNavigation.boundary w) (j : Nat) :
    x ≤ offset c j w := by unfold offset; omega

theorem unit_power (p : ClockBase.Prepared c 0 4 w t) (fit : 1 < 2^widthAt c w) :
    ∃ u, Exec (0 : Position w) (offset c 1 w) (offset c 4 w) (call true 3) t u false ∧
      Ready c 0 w u := by
  let z := cleared c w
  have size : z.length = widthAt c w := List.length_replicate
  have zero : value z = 0 := Transfer.zeros _
  have f : flag true z = false := by
    cases eq : flag true z with
    | false => rfl
    | true =>
      have := (overflow_iff z).mp eq
      rw [size] at this
      omega
  have stored : Stores t (offset c 1 w) z := p.other (by decide) (by decide)
  have run := remote (0 : Position w) true 2 p.valid (by decide : 1+(2+1) < 5) size stored
  rw [f] at run
  obtain ⟨ys,len,val,base⟩ := p.base
  refine ⟨_,run,?_,digits true z,ys,?_,?_,val⟩
  · intro x hx
    exact (Transfer.outside_write stored (width true z) (.inl (early hx 1))).trans
      (p.length_cells x hx)
  · exact ⟨⟨⟨valid_update true p.valid (by decide : 1 < 5) size,len,size,
        other_slot true size (by decide : 0 ≠ 1) len base,
        other_slot true size (by decide : 2 ≠ 1) size (p.other (by decide) (by decide))⟩,
      size,other_slot true size (by decide : 3 ≠ 1) size (p.other (by decide) (by decide))⟩,
      (width true z).trans size,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)⟩
  · rw [succ_of_no_overflow z f,zero,Nat.pow_zero]

theorem next_power (p : Ready c e w t) (fit : (w.length+2)^(e+1) < 2^widthAt c w) :
    ∃ u, Exec (0 : Position w) (Multiply.low c (slot (odd e)) 0 (slot (!(odd e))) 3 w)
      (offset c 4 w) (factor (odd e)) t u true ∧ Ready c (e+1) w u := by
  obtain ⟨xs,ys,s,power,base⟩ := p.registers
  have prod : value xs * value ys = (w.length+2)^(e+1) := by rw [power,base,Nat.pow_succ]
  obtain ⟨u,ds,run,data,total,frame⟩ :=
    Multiply.exact_product 0 (positions (odd e)) s (by rwa [prod])
  refine ⟨u,run,?_,ds,ys,?_,total.trans prod,base⟩
  · intro x hx
    exact (frame x (.inl (early hx _)) (.inl (early hx _))).trans (p.length_cells x hx)
  · rw [odd,Bool.not_not]
    exact ⟨⟨⟨data.add.valid,data.add.sourceWidth,data.len,data.add.source,data.counter⟩,
      data.add.tmpWidth,data.add.tmp⟩,data.add.targetWidth,data.add.target⟩

def Finished {n : Nat} (M : Transducer n 1) (c e : Nat) (w : List Bool) (bound : Nat) :=
  ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
    (M.run w v).head = offset c 4 w ∧ Ready c e w (M.run w v).tape ∧
    M.output w v = [] ∧ M.space w v ≤ bound

private theorem finish {n v bound lo : Nat} {M : Transducer n 1} {R : Routine} {f : Bool}
    (first : M.FirstHalt w v) (input : (M.run w v).input = 0)
    (head : (M.run w v).head = offset c 4 w) (out : M.output w v = [])
    (space : M.space w v ≤ bound)
    (step : ∃ u, Exec (0 : Position w) lo (offset c 4 w) R (M.run w v).tape u f ∧
      Ready c e w u) : Finished (M.chain R.runOn) c e w bound := by
  obtain ⟨u,run,p⟩ := step
  obtain ⟨k,hk,eq,o,b⟩ := run.chain_run first input head rfl
  refine ⟨k,hk,?_,?_,?_,o.trans out,Nat.le_trans (Nat.le_of_eq b) space⟩
  all_goals rw [eq]
  · rfl
  · rfl
  · exact p

/-- All prefixes inherit the very same space bound from the base loader. -/
theorem powers {bound : Nat}
    (loaded : let M := ClockBase.machine c 0 4
      ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
        (M.run w v).head = offset c 4 w ∧ ClockBase.Prepared c 0 4 w (M.run w v).tape ∧
        M.output w v = [] ∧ M.space w v ≤ bound)
    (cap : ∀ i ≤ e, (w.length+2)^i < 2^widthAt c w) :
    Finished (machine c e) c e w bound := by
  induction e with
  | zero =>
    obtain ⟨v,hv,input,head,p,out,b⟩ := loaded
    rw [machine]
    exact finish hv input head out b (unit_power p (by simpa using cap 0 (by decide)))
  | succ e ih =>
    obtain ⟨v,hv,input,head,p,out,b⟩ := ih (fun i le => cap i (by omega))
    rw [machine]
    exact finish hv input head out b (next_power p (cap _ (Nat.le_refl _)))

/-- For each fixed stream, one machine computes the exact polynomial
budget on every word. Rounding to the game horizon is a later operation. -/
theorem stream_power (n a k : Nat) :
    ∃ c : Nat, ∀ w : List Bool,
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      Finished (machine c k) c k w ((4+5*(3*c+2))*(w.length+2).log2) := by
  obtain ⟨c,all⟩ := ClockBase.stream_base n a k 0 4 (by decide)
  refine ⟨c,fun w => ?_⟩
  obtain ⟨lim,cap,loaded⟩ := all w
  exact ⟨lim,powers loaded cap⟩

end ATL.Complexity.ClockPower
