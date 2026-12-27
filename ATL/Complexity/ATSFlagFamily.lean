import ATL.Complexity.ATSFlagContext

/-! Parallel supply, composition and erasure of the auxiliary context. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex ATSOracleTape.Setup
variable {X I J K Q : Type} {C : Context X}
  {b : X → Stacks J Bool} {z : X → Stacks I Bool} {u v : X → Word}

theorem together {R T : Type} (P : Program Q K Bool) (D : Program R T Bool)
    (a : K → Option J) (b : T → Option J) (s : Stacks J Bool) (t : Nat) :
    (P.together D).runFrom ((P.together D).enter (Sum.elim a b) s) t =
      Program.paired (P.runFrom (P.enter a s) t) (D.runFrom (D.enter b s) t) := by
  induction t with
  | zero =>
    simp only [Program.runFrom,Program.enter,Program.paired,Program.together]
    congr 1
    funext i
    cases i <;> rfl
  | succ t ih => rw [Program.runFrom,ih,Program.together_tick]; rfl

theorem Bank.pair (h : Bank C b) (g : Bank C z) :
    Bank C (fun x => Sum.elim (b x) (z x)) := by
  obtain ⟨Q,K,lq,lk,P,a,r,d,f⟩ := h
  obtain ⟨R,T,lr,lt,D,l,u,e,v⟩ := g
  let ports : J ⊕ I → Option (K ⊕ T) :=
    Sum.elim (fun i => (r i).map .inl) (fun i => (u i).map .inr)
  refine ⟨Q × R,K ⊕ T,inferInstance,inferInstance,P.together D,Sum.elim a l,ports,
    max d e,fun x => ?_⟩
  obtain ⟨m,pm,okm,em⟩ := f x
  obtain ⟨n,pn,okn,en⟩ := v x
  refine ⟨Program.paired m n,⟨_,Nat.le_refl _,?_⟩,?_,?_⟩
  · rw [together,stopped P pm okm (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d e)),
      stopped D pn okn (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d e))]
  · simp [Program.paired,Program.together,okm,okn]
  · dsimp only
    rw [← em,← en]
    funext i
    cases i with
    | inl i => simp only [Program.route,ports,Sum.elim_inl]; cases r i <;> rfl
    | inr i => simp only [Program.route,ports,Sum.elim_inr]; cases u i <;> rfl

theorem Bank.pass [Listing Q] [Listing K] (h : Bank C b)
    (P : Program Q K Bool) (link : K → Option J) (out : K) (c r : Nat)
    (step : ∀ x l, Fits (b x) l → ∃ y,
      P.Path (P.enter link (b x)) (c*(l+1)^r) y ∧
      P.answer y.control = some true ∧ y.stacks out = v x) :
    Emit C v := by
  obtain ⟨d,f⟩ := h.length
  apply h.bind (e:=c.log2+1+(d+1)*r) P link (fun _ => some out)
  intro x
  obtain ⟨y,a,yes,g⟩ := step x _ (f x)
  exact ⟨y,a.mono (grow (Nat.le_refl _) c r),yes,funext (fun _ => g)⟩

theorem reverse (h : Emit C u) : Emit C (fun x => (u x).reverse) := by
  apply h.pass turn turnSource true 1 1
  intro x l f
  have a : turn.enter turnSource (fun _ : Unit => u x) = reverseState false (u x) [] := by
    unfold Program.enter reverseState
    congr 1
    funext i
    cases i <;> rfl
  rw [a,Nat.one_mul,Nat.pow_one]
  exact ⟨_,(turnPath _ _).mono (Nat.succ_le_succ (f ())),rfl,List.append_nil _⟩

def source (s k j : Nat) : Context Word where
  size := List.length
  Port := Axis
  data w := values w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j)
  bound := (setup s k j).length

theorem source_iff (s k j : Nat) (f : Word → Word) :
    Emit (source s k j) f ↔ Writes s k j f := by
  simp only [Emit,Bank,source,Writes,Generates,entry,List.map_id]
  rfl

end ATL.Complexity.ATSRetained.Family
