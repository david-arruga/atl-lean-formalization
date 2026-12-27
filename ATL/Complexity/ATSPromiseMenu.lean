import ATL.Complexity.ATSPromiseView

/-! Retrieve an arbitrary proposal and the number of proposals
for each player. Both addresses are computed on the same input. -/
namespace ATL.Complexity.ATSPromise.View
open Encoding Listed ATSRetained.Family ATSPrintIndex
variable {X : Type} {C : Context X} {s : X → Source}
  {i : (x : X) → Fin (s x).states.val} {j : (x : X) → Fin (s x).players.val}

theorem strip {n : X → Nat} {u w : X → Word} (a : Emit C (fun x => u x ++ w x))
    (b : Num C n) (l : ∀ x, (u x).length = n x) : Emit C w := by
  have t : Emit C (fun x => (u x ++ w x).drop (n x)) := suffix b a (fun _ => false) true
  simpa only [← l,List.drop_left] using t

def actions (a : Source) (t : Fin a.states.val) (b : Fin a.players.val) :=
  (a.rows t).moves b

def afterMenu (a : Source) (t : Fin a.states.val) (b : Fin a.players.val) :=
  Skip.choices ((Skip.moves (a.rows t)).drop (b.val+1)) ++ rest a t

theorem atMenu (v : View C s) (b : Num C (fun x => (i x).val))
    (c : Num C (fun x => (j x).val)) :
    Num C (fun x => (actions (s x) (i x) (j x)).length) ∧
    Emit C (fun x => Skip.proposals (actions (s x) (i x) (j x)) ++
      afterMenu (s x) (i x) (j x)) := by
  have t := strip (v.atRow b) v.atoms (fun _ => Vector.length_toList)
  let m := fun x => Skip.moves ((s x).rows (i x))
  have l (x : X) : (j x).val < (m x).length := by simp [m,Skip.moves]
  have e (x : X) : Skip.choices (m x) ++ rest (s x) (i x) =
      Skip.choices ((m x).take (j x).val) ++
      (Skip.choices ((m x).drop (j x).val) ++ rest (s x) (i x)) := split _ _ _ _
  change Emit C (fun x => Skip.choices (m x) ++ rest (s x) (i x)) at t
  simp only [e] at t
  have d := Skip.menuPrefix t
    (by simpa only [List.length_take,Nat.min_eq_left (Nat.le_of_lt (l _))] using c) v.width
  have g (x : X) : (m x)[(j x).val]'(l x) =
      (⟨actions (s x) (i x) (j x),((s x).rows (i x)).positive (j x)⟩ :
        Wire.Menu (s x).states.val) := by simp [m,Skip.moves,actions]
  simp only [Skip.choices,front _ _ _ (l _) _,g] at d
  have a (q : Nat) (y : Wire.Menu q) (w : Word) :
      (Wire.menu q).bits y ++ w = putHeader y.val.length (Skip.proposals y.val ++ w) :=
    Skip.form (Field.dest q).list y.val w
  simp only [a] at d
  exact Header.read d

theorem atAction (v : View C s) (b : Num C (fun x => (i x).val))
    (c : Num C (fun x => (j x).val))
    {a : (x : X) → Fin (actions (s x) (i x) (j x)).length}
    (h : Num C (fun x => (a x).val)) :
    VectorOf C (A:=fun x => Fin (s x).states.val) (fun _ t => unary t.val)
      (fun x => (actions (s x) (i x) (j x)).get (a x)) := by
  let m := fun x => actions (s x) (i x) (j x)
  have t := (v.atMenu b c).2
  have e (x : X) (w : Word) : Skip.proposals (m x) ++ w =
      Skip.proposals ((m x).take (a x).val) ++ (Skip.proposals ((m x).drop (a x).val) ++ w) :=
    split _ _ _ _
  change Emit C (fun x => Skip.proposals (m x) ++ afterMenu (s x) (i x) (j x)) at t
  simp only [e] at t
  have l (x : X) : (a x).val < (m x).length := (a x).isLt
  have d := Skip.actionPrefix t
    (by simpa only [List.length_take,Nat.min_eq_left (Nat.le_of_lt (l _))] using h) v.width
  simp only [Skip.proposals,front _ _ _ (l _) _] at d
  exact (Proposal.read v.states (fun x => (s x).states.property) d).1

end ATL.Complexity.ATSPromise.View
