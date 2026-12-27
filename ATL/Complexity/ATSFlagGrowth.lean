import ATL.Complexity.ATSRetainedTargets

/-! Any intermediate bank produced within a polynomial path bound
already has a polynomial length bound, before the next stage runs.
The bound applies to each track, even for an unused input port. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSOracleTape.Setup
variable {Q K A J : Type} {s k j : Nat}

theorem runFits (P : Program Q K A) (x : ATSStack.State Q K A)
    {l : Nat} (h : Fits x.stacks l) (t : Nat) :
    Fits (P.runFrom x t).stacks (l+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Program.runFrom,Program.tick]
    split
    · exact fun i => Nat.le.step (ih i)
    · exact ih.edit _

theorem routeFits {x : Stacks K A} {u : Nat} (h : Fits x u)
    (link : J → Option K) : Fits (Program.route link [] x) u := by
  intro i
  simp only [Program.route]
  cases link i with
  | none => exact Nat.zero_le _
  | some a => exact h a

theorem Generates.length {x : Word → Stacks J Bool} (g : Generates s k j x) :
    ∃ d : Nat, ∀ w : Word, Fits (x w) ((w.length+2)^d) := by
  obtain ⟨Q,K,lq,lk,G,wire,ports,d,f⟩ := g
  let e := max (degree s k j) d+2
  refine ⟨max 1 e+2,fun w => ?_⟩
  obtain ⟨y,path,_,eq⟩ := f w
  obtain ⟨i,le,atEnd⟩ := feed_path G id id wire s k j (fun _ => rfl) w _ _ path
  let R := feed G id id wire s k j
  have fit := runFits R (R.initial w) (R.initial_fits w) i
  rw [atEnd] at fit
  rw [← eq]
  apply routeFits _ ports
  intro a
  have b := fit (.inr a)
  have t : i ≤ (w.length+2)^e := Nat.le_trans le (feed_bound ..)
  apply Nat.le_trans b
  apply Nat.le_trans _ (feed_bound w.length 1 e)
  rw [Nat.pow_one]
  omega

theorem grow {v N d : Nat} (h : v ≤ (N+2)^d) (c r : Nat) :
    c*(v+1)^r ≤ (N+2)^(c.log2+1+(d+1)*r) := by
  have a : v+1 ≤ (N+2)^(d+1) := by
    have := Nat.pow_pos (n:=d) (show 0 < N+2 by omega)
    rw [Nat.pow_succ,Nat.mul_add]
    omega
  apply Nat.le_trans _ (ATSPrintDimensions.absorb c N ((d+1)*r))
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left a r)

theorem Generates.pass [Listing Q] [Listing K]
    {u v : Word → Word} (h : Generates s k j (single u))
    (P : Program Q K Bool) (link : K → Option Unit) (out : K) (c r : Nat)
    (step : ∀ w, ∃ y, P.Path (P.enter link (single u w)) (c*((u w).length+1)^r) y ∧
      P.answer y.control = some true ∧ y.stacks out = v w) :
    Generates s k j (single v) := by
  obtain ⟨d,l⟩ := h.length
  apply h.bind (e:=c.log2+1+(d+1)*r) P link (fun _ => some out)
  intro w
  obtain ⟨y,a,yes,f⟩ := step w
  exact ⟨y,a.mono (grow (l w ()) c r),yes,funext (fun _ => f)⟩

end ATL.Complexity.ATSRetained
