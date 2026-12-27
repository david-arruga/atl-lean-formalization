import ATL.Complexity.ImplicitWideMembership
import ATL.Complexity.ATSAdaptiveHistory

/-! An ordinary polynomial decider can be applied to a generated word. Copy its actual answer to a fresh stack. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

variable {Q K : Type} (P : Program Q K Bool)

def report : Program (Option Q) (Option K) Bool where
  start := some P.start
  input _ := none
  answer q := if q.isSome then none else some true
  instruction q c := match q with
    | none => (none,fun _ => .stay)
    | some u =>
      match P.answer u with
      | some b => (none,fun | none => .push b | _ => .stay)
      | none =>
        let e := P.instruction u (fun i => c (some i))
        (some e.1,fun | none => .stay | some i => e.2 i)

def inside (x : State Q K Bool) : State (Option Q) (Option K) Bool :=
  ⟨some x.control,fun | none => [] | some i => x.stacks i⟩

theorem simulate (x : State Q K Bool) (t : Nat) :
    (report P).Path (inside x) t (inside (P.runFrom x t)) := by
  induction t generalizing x with
  | zero => exact .refl _
  | succ t ih =>
    rw [Program.runFrom_step]
    cases e : P.answer x.control with
    | some b =>
      have eq : P.tick x = x := by rw [Program.tick,e]
      rw [eq]
      exact (ih x).mono (by omega)
    | none =>
      have h : (report P).Path (inside x) 1 (inside (P.tick x)) := by
        apply Program.Path.step
        simp only [inside,Program.tick,report,e,Option.isSome_some,if_true,tops]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      exact (h.trans (ih _)).mono (by omega)

theorem finish (x : State Q K Bool) (b : Bool) (h : P.answer x.control = some b) :
    ∃ y, (report P).Path (inside x) 1 y ∧
      (report P).answer y.control = some true ∧ y.stacks none = [b] := by
  refine ⟨_,Program.Path.step rfl,?_⟩
  simp only [inside,Program.tick,report,h,Option.isSome_some,if_true]
  exact ⟨rfl,rfl⟩

theorem invoke {X : Type} {C : Context X} {w : X → Word} {V : Language}
    (p : InP V) (a : Emit C w) : Test C (fun x => V (w x)) := by
  obtain ⟨d,n,c,M,dec⟩ := p
  let G := Ordinary.program M
  refine ⟨fun x => ATSOracleTape.Adaptive.accept M d (w x),?_,
    fun x => ATSOracleTape.Adaptive.accept_iff M d dec _⟩
  let link : Option (Ordinary.Track c) → Option Unit :=
    fun k => k.bind fun i => if i.1 then some () else none
  apply a.pass (report G) link none (2^d+2) d
  intro x l fit
  have t := dec (w x)
  obtain ⟨i,u,b,h,_⟩ := t
  dsimp only at u
  have e : (report G).enter link (fun _ => w x) = inside (G.initial (w x)) := by
    unfold Program.enter inside Program.initial G
    congr 1
    funext j
    cases j with
    | none => rfl
    | some j => cases g : j.1 <;> simp [link,Program.route,g,Ordinary.program]
  rw [e]
  have z := simulate G (G.initial (w x)) (i+1)
  rw [Program.runFrom_initial] at z
  have q := (Ordinary.observe M (w x) i).trans h.1
  obtain ⟨y,f,r,o⟩ := finish G _ b q
  refine ⟨y,(z.trans f).mono ?_,r,?_⟩
  · have l1 : (w x).length ≤ l := fit ()
    have t := Nat.pow_le_pow_left (show (w x).length+2 ≤ 2*(l+1) by omega) d
    rw [Nat.mul_pow] at t
    rw [Nat.add_mul]
    have := Nat.one_le_pow d (l+1) (by omega)
    omega
  · have u := M.persists h.1 u
    change y.stacks none = [ATSOracleTape.Adaptive.accept M d (w x)]
    rw [o,ATSOracleTape.Adaptive.accept,u]
    rfl

end ATL.Complexity.Implicit.Sequential
