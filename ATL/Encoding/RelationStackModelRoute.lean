import ATL.Encoding.RelationStackModelCodes

/-! Rejecting exits compose across routing and protected lanes.
In particular, rejecting the second model must not start unpacking. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {Q R S I J : Type}

theorem extended_reject {A : Stage Q R I} {p s d} (h : Reject A p s d) (f : Data J) :
    Reject (extendStage A) p (joinData s f) d := by
  have heads (v : Data I) : (fun i => column (joinData v f) 0 (.inl i)) = column v 0 := rfl
  induction h with
  | stop halt => exact .stop halt
  | @more _ _ _ q a live step _ ih =>
    refine Reject.more (q := q) (a := protect a) live ?_ ?_
    · simp only [extendStage,heads,step]
    · rw [protect_eq]
      exact ih

variable (A : Stage Q R I) (B : Stage R S I)

theorem right_reject {r s d} (h : Reject B r s d) :
    Reject (splice A B) (.inr r) s d := by
  induction h with
  | stop halt => exact .stop halt
  | @more _ _ _ q a live step _ ih =>
    refine Reject.more (q := .inr q) (a := a) live ?_ ih
    simp [splice,step]

theorem after_reject {p s d r t e} (h : Transfer A p s d r t) (g : Reject B r t e) :
    Reject (splice A B) (.inl p) s (d+e) := by
  induction h with
  | @exit _ _ r a live step =>
    rw [Nat.one_add]
    refine Reject.more (q := .inr r) (a := a) live ?_ (right_reject A B g)
    simp [splice,step]
  | @more _ _ _ q a _ _ live step _ ih =>
    rw [Nat.succ_add]
    refine Reject.more (q := .inl q) (a := a) live ?_ (ih g)
    simp [splice,step]

open Wire.Pull.Project

def modelSaved (w m : Word) : Data SweepLane :=
  joinData (pack (startBank w)) (five m [] [] [] [])

def modelBank (d : RowMachine.Deck Word) (w m : Word) : Data PairLane :=
  joinData (joinData (deck d) emptyData) (modelSaved w m)

def modelInput (u w m : Word) := modelBank (Model.boot u).2 w m

def routeModel (next : R) (a : Plan PairLane) :=
  splice (extendStage (extendStage (modelStage ()))) (sendTo next a)

def modelTicks (x : Source) := Model.time x+1+1

variable (next : R) (a : Plan PairLane) (x : Source) (w m : Word)

theorem route_valid (ok : x.Valid) :
    Transfer (routeModel next a) (routeModel next a).start (modelInput (Model.source x) w m)
      (modelTicks x) next (apply a (modelBank (Model.final x [] .done).2 w m)) := by
  have g := extended_transfer (extended_transfer (valid_model () x ok)
    (emptyData (I := Fin 3))) (modelSaved w m)
  exact splice_run _ _ g (sent next a _)

theorem route_invalid (bad : ¬ x.Valid) :
    ∃ t ≤ Model.time x, Reject (routeModel next a) (routeModel next a).start
      (modelInput (Model.source x) w m) t := by
  obtain ⟨t,le,g⟩ := invalid_model () x bad
  exact ⟨t,le,splice_reject _ (extended_reject (extended_reject g emptyData) (modelSaved w m))⟩

def secondModel : Plan PairLane := route fun
  | .inl (.inl (.inr i)) => if i.val = 3 then some (.inr (.inl 0)) else none
  | .inr (.inl i) => if i.val = 0 then some (.inl (.inl (.inr 4))) else none
  | .inr (.inr i) => if i.val = 0 then some (.inr (.inr 0)) else none
  | _ => none

def toUnpack : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => if i.val = 0 then some (.inr (.inl 0)) else none
  | .inr (.inl i) => if i.val = 0 then some (.inl (.inl (.inr 4))) else none
  | .inl (.inl (.inr i)) => if i.val = 0 then some (.inr (.inr 0)) else none
  | _ => none

theorem next_model :
    apply secondModel (modelBank (Model.final x [] .done).2 w m) =
      modelInput w (Model.result x).reverse m := by
  simp only [Model.final,push,List.append_nil]
  exact pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

theorem to_unpack (z : Instance) :
    apply toUnpack (modelBank (Model.final (Relation.source (rhs z)) [] .done).2
      (Model.result (Relation.source (lhs z))).reverse z.mask.toList.reverse) =
        unpackData z := by
  simp only [Model.final,push,List.append_nil]
  exact pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

end ATL.Encoding.Listed.Relation.StackSweep
