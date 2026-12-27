import ATL.Complexity.ATSCheckedProposal

/-! A total sampler for arbitrary stack programs. Consume one
counter symbol even if the body has stopped. The specified result
is the actual stack at that time, including on malformed inputs. -/
namespace ATL.Complexity.ATSPromise.Sample
open Encoding ATSStack ATSRetained.Family
open ATSPrintIndex (unary)
variable {Q K J X : Type} (P : Program Q K Bool)

def table : Program (Option Q) (Option K) Bool where
  start := some P.start
  input _ := none
  answer q := if q.isSome then none else some true
  instruction q c := match q with
    | none => (none,fun _ => .stay)
    | some v =>
      if (c none).isSome then
        match P.answer v with
        | some _ => (some v,fun | none => .pop | some _ => .stay)
        | none =>
          let d := P.instruction v (fun k => c (some k))
          (some d.1,fun | none => .pop | some k => d.2 k)
      else (none,fun _ => .stay)

def atTime (s : State Q K Bool) (n : Nat) : State (Option Q) (Option K) Bool :=
  ⟨some s.control,fun | none => unary n | some k => s.stacks k⟩

def done (s : State Q K Bool) : State (Option Q) (Option K) Bool :=
  ⟨none,(atTime s 0).stacks⟩

theorem step (s : State Q K Bool) (n : Nat) :
    (table P).tick (atTime s (n+1)) = atTime (P.tick s) n := by
  cases h : P.answer s.control <;>
    simp only [Program.tick,table,atTime,tops,h,unary,List.replicate_succ,List.head?_cons,
      Option.isSome_some,if_true] <;> congr 1 <;> funext i <;> cases i <;> rfl

theorem path (s : State Q K Bool) (n : Nat) :
    (table P).Path (atTime s n) (n+1) (done (P.runFrom s n)) := by
  induction n generalizing s with
  | zero => exact .step (congrArg (State.mk none) (by funext i; cases i <;> rfl))
  | succ n ih =>
    rw [Program.runFrom_step]
    exact ((Program.Path.step (step P s n)).trans (ih _)).mono (by omega)

def wire (link : K → Option J) : Option K → Option (Unit ⊕ J)
  | none => some (.inl ())
  | some k => (link k).map Sum.inr

theorem run [Listing Q] [Listing K] {C : Context X} {u : X → Stacks J Bool} {n : X → Nat}
    (link : K → Option J) (o : K) (a : Bank C u) (b : Num C n) :
    Emit C (fun x => (P.runFrom (P.enter link (u x)) (n x)).stacks o) := by
  apply (b.pair a).pass (table P) (wire link) (some o) 1 1
  intro x l fit
  have t : (unary (n x)).length ≤ l := fit (.inl ())
  rw [unary,List.length_replicate] at t
  have e : (table P).enter (wire link) (Sum.elim (fun _ : Unit => unary (n x)) (u x)) =
      atTime (P.enter link (u x)) (n x) := by
    unfold Program.enter atTime
    congr 1
    funext j
    cases j with
    | none => rfl
    | some j => simp only [Program.route,wire]; cases link j <;> rfl
  rw [e,Nat.one_mul,Nat.pow_one]
  exact ⟨_,(path P _ _).mono (by omega),rfl,rfl⟩

end ATL.Complexity.ATSPromise.Sample
