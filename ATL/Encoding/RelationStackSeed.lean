import ATL.Encoding.RelationStackSeedCodes

/-! Generate the reversed matrix seed from the two label tapes.
The other fields remain unreadable until the last routing sweep. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type}

def seedBank (s : Stack.Bank Word) (f : Data Extra) (w : Data (Fin 3)) (g : Data Extra) :
    Data PairLane := joinData (joinData (joinData (pack s) f) w) (joinData emptyData g)

def saveSeed : Plan PairLane := route fun
  | .inl (.inl (.inl _)) => none
  | .inr (.inl i) => some (.inl (.inl (.inl i)))
  | j => some j

theorem save_seed (s : Stack.Bank Word) (f : Data Extra) (w : Data (Fin 3)) (g : Data Extra) :
    apply saveSeed (seedBank s f w g) = fieldBank f w (joinData (pack s) g) :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

def seedStage (target : R) :=
  let D := routed Seed.prog .start () (keepAll (I := SweepLane))
  splice (extendStage (extendStage D)) (sendTo target saveSeed)

def seedStageCode : FiniteCode (stageType (seedStage ())) :=
  ⟨_,(seedCode.sum Numbering.unit).sum Numbering.unit⟩

variable (z : Instance)

def rawFields := five (Unpack.point (leftBare z)) (Streams.destinations (leftBare z))
  (Unpack.point (rightBare z)) (Streams.destinations (rightBare z)) z.mask.toList.reverse

def savedRows := five (menuStream (lhs z)) (menuStream (rhs z)) (Stack.unary z.left.players.val) [] []

def seedInput := Seed.launch z.left.states.val z.states.val z.left.atoms.val
  (Streams.labels (leftBare z)) (Streams.labels (rightBare z)) []

def seedData := seedBank (seedInput z).data (rawFields z)
  (fieldWidths z.left.states.val z.states.val) (savedRows z)

def seedSteps := Seed.time z.left.states.val z.states.val z.left.atoms.val+3

theorem seed_run (next : R) :
    Transfer (seedStage next) (seedStage next).start (seedData z) (seedSteps z) next
      (binaryData z) := by
  have g := Seed.first (Initial.left z) (Initial.right z) []
  have e : seedInput z = Seed.launch z.left.states.val z.states.val z.left.atoms.val
      (Seed.dense (Initial.left z)) (Seed.dense (Initial.right z)) [] := by
    rw [Initial.left,Initial.right,Initial.dense_eq,Initial.dense_eq]
    rfl
  have h := routed_local Seed.prog () (keepAll (I := SweepLane)) (rawFields z) g
  rw [keep_eq] at h
  let w := fieldWidths z.left.states.val z.states.val
  have f := sent next saveSeed (seedBank (savedSeed z) (rawFields z) w (savedRows z))
  rw [save_seed] at f
  unfold seedData
  rw [e]
  exact splice_run _ _ (d := Seed.time z.left.states.val z.states.val z.left.atoms.val+2)
    (e := 1) (extended_transfer (extended_transfer h w) (joinData emptyData (savedRows z))) f

def seedBudget (n : Nat) := Seed.time n n n+3

theorem seed_bound : seedSteps z ≤ seedBudget (pair.bits z).length := by
  obtain ⟨a,b⟩ := Relation.both z
  exact Nat.add_le_add_right (Seed.mono _ a.states b.states a.atoms) 3

theorem seed_poly : Pipeline.Polynomial seedBudget := by
  unfold seedBudget
  simp only [Seed.time,Seed.rowTime,Seed.resetTime,Seed.cellTime,Seed.slide]
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul

def seedSuffix (K : Nat) (back : Bool) : Suffix PairLane K back :=
  let T := binarySuffix K back
  prepend T (seedStage T.device.start) seedStageCode seedData seedBudget
    seed_poly (fun w _ _ => ⟨_,seed_bound w,seed_run w _⟩)

theorem seed_first (K : Nat) (back : Bool) :
    let T := seedSuffix K back
    First T.device T.device.start (seedData z)
      (seedSteps z+(binarySteps z+(groupingSteps z+indexSteps z back))) (VM.decision z back) :=
  transfer _ _ (seed_run z _) (binary_first z K back)

open Physical

def physicalSeed (K : Nat) (s : Data PairLane) : Initial.State K :=
  let a := fun i => place (s (.inl (.inl (.inr i))))
  let w := fun i => place (s (.inl (.inr i)))
  let b := fun i => place (s (.inr (.inr i)))
  let seed : Local.State Seed.PC := ⟨.start,unpack fun i => s (.inl (.inl (.inl i)))⟩
  .write ⟨b 2,w 0,w 0,a 0,b 0,a 1⟩ ⟨b 2,w 1,w 1,a 2,b 1,a 3⟩ (a 4) (Local.install seed)

theorem seed_forward (K : Nat) :
    physicalSeed K (seedData z) = Initial.forward (Prepare.answer z) := rfl

end ATL.Encoding.Listed.Relation.StackSweep
