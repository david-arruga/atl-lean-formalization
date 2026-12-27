import ATL.Complexity.ATSFlagSwitch

/-! Drop a unary offset. The input may be shorter than the offset.
Alongside the suffix return an arbitrary fixed test of its head. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex
namespace Drop

def table (p : Option Bool → Bool) : Program Bool Bool Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ c :=
    if (c false).isSome then (false,fun _ => .pop)
    else (true,fun i => if i then .stay else .push (p (c true)))

def pos (q : Bool) (x y : Word) : State Bool Bool Bool :=
  ⟨q,fun i => if i then y else x⟩

theorem path (p : Option Bool → Bool) (n : Nat) (w : Word) :
    (table p).Path (pos false (unary n) w) (n+1)
      (pos true [p (w.drop n).head?] (w.drop n)) := by
  induction n generalizing w with
  | zero => exact .step (congrArg (State.mk true) (by funext i; cases i <;> rfl))
  | succ n ih =>
    have step : (table p).Path (pos false (unary (n+1)) w) 1
        (pos false (unary n) w.tail) :=
      .step (congrArg (State.mk false) (by funext i; cases i <;> rfl))
    have eq : w.drop (n+1) = w.tail.drop n := by cases w <;> simp
    rw [eq]
    exact (step.trans (ih _)).mono (by omega)

end Drop

variable {X : Type} {C : Context X} {b c : X → Bool} {u : X → Word} {n m : X → Nat}

theorem suffix (h : Num C n) (a : Emit C u) (p : Option Bool → Bool) (port : Bool) :
    Emit C (fun x => if port then (u x).drop (n x) else [p ((u x).drop (n x)).head?]) := by
  apply (h.pair a).pass (Drop.table p) joinWire port 1 1
  intro x l fit
  have eq : (Drop.table p).enter joinWire
      (Sum.elim (fun _ : Unit => unary (n x)) (fun _ : Unit => u x)) =
      Drop.pos false (unary (n x)) (u x) := by
    unfold Program.enter Drop.pos
    congr 1
    funext i
    cases i <;> rfl
  have g : (unary (n x)).length ≤ l := fit (.inl ())
  rw [unary,List.length_replicate] at g
  dsimp only
  rw [eq,Nat.one_mul,Nat.pow_one]
  exact ⟨_,(Drop.path p _ _).mono (by omega),rfl,rfl⟩

theorem sub (a : Num C n) (d : Num C m) : Num C (fun x => n x - m x) := by
  have h : Emit C (fun x => (unary (n x)).drop (m x)) := suffix d a (fun _ => false) true
  simpa only [Num,unary,List.drop_replicate] using h

theorem lookup (a : Emit C u) (h : Num C n) (p : Option Bool → Bool) :
    Bit C (fun x => p ((u x)[n x]?)) := by
  have g : Bit C (fun x => p ((u x).drop (n x)).head?) := suffix h a p false
  simpa only [List.head?_drop] using g

theorem lt (a : Num C n) (d : Num C m) : Bit C (fun x => decide (n x < m x)) := by
  have g := lookup d a Option.isSome
  have e (x : X) : ((unary (m x))[n x]?).isSome = decide (n x < m x) := by
    apply Bool.eq_iff_iff.mpr
    simp [unary]
  simpa only [e] using g

theorem mux (p : Bit C b) {u v : X → Bool} (a : Bit C u) (d : Bit C v) :
    Bit C (fun x => if b x then u x else v x) := by
  have eq (x : X) : [if b x then u x else v x] = (if b x then [u x] else [v x]) := by
    cases b x <;> rfl
  simpa only [Bit,eq] using branch p a d

theorem gate (f : Bool → Bool → Bool) (p : Bit C b) (q : Bit C c) :
    Bit C (fun x => f (b x) (c x)) := by
  have eq (x : X) : f (b x) (c x) =
      (if b x then (if c x then f true true else f true false)
       else (if c x then f false true else f false false)) := by
    cases b x <;> cases c x <;> rfl
  simp only [eq]
  exact mux p (mux q (letter C _) (letter C _)) (mux q (letter C _) (letter C _))

theorem equal (a : Num C n) (d : Num C m) : Bit C (fun x => n x == m x) := by
  have e (x : X) : (n x == m x) = (!(decide (n x < m x)) && !(decide (m x < n x))) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  simp only [e]
  exact gate (fun i j => !i && !j) (lt a d) (lt d a)

end ATL.Complexity.ATSRetained.Family
