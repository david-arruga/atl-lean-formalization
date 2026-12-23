import ATL.Encoding.RelationStackRaw

/-! A bounded prefix on every binary input. Bad syntax, a player
count above the cap and either failed model check all reject. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type} (K : Nat) (next : R)

def validationStage :=
  let C := checkModels next
  let B := splice (splitStage C.start) C
  splice (rawStage K B.start) B

def validationCode : FiniteCode (stageType (validationStage K ())) :=
  sumCode ⟨_,(Numbering.fin (K+1)).sum readerCode⟩
    (sumCode ⟨_,splitCode.sum Numbering.unit⟩ checkModelsCode)

def validationBudget (K n : Nat) := K+26*n+4+(3*n+5+modelBudget K n)

theorem validation_poly : Pipeline.Polynomial (validationBudget K) := by
  unfold validationBudget modelBudget work
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul | apply Pipeline.Polynomial.power

theorem raw_path (w : Word) :
    ∃ t ≤ validationBudget K w.length,
      match permitted K w with
      | none => Reject (validationStage K next) (validationStage K next).start (rawData w) t
      | some z => Transfer (validationStage K next) (validationStage K next).start
          (rawData w) t next (unpackData z) := by
  let C := checkModels next
  let B := splice (splitStage C.start) C
  obtain ⟨i,a,f⟩ := reader_run K B.start w
  unfold validationBudget
  cases e : Reader.read K w with
  | none =>
    have bad : permitted K w = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro z h
      obtain ⟨eq,hk,_⟩ := (permitted_iff ..).mp h
      exact Nat.not_le_of_lt ((Reader.read_none ..).mp e z eq) hk
    rw [e] at f
    rw [bad]
    exact ⟨i,by omega,splice_reject B f⟩
  | some l =>
    rw [e] at f
    obtain ⟨z,rfl,hk,rfl⟩ := (Reader.read_iff ..).mp e
    obtain ⟨j,b,g⟩ := split_run C.start z
    have d := models_bound z K hk
    by_cases ok : legal z
    · rw [(permitted_iff ..).mpr ⟨rfl,hk,ok⟩]
      exact ⟨i+(j+modelSteps z),by omega,splice_run _ _ f
        (splice_run _ _ g (models_valid next z ok))⟩
    · have bad : permitted K (pair.bits z) = none := by
        apply Option.eq_none_iff_forall_not_mem.mpr
        intro y h
        obtain ⟨eq,_,valid⟩ := (permitted_iff ..).mp h
        have u := (decoded _ y).mpr eq
        rw [(decoded _ z).mpr rfl] at u
        exact ok ((Option.some.inj u).symm ▸ valid)
      rw [bad]
      obtain ⟨k,c,r⟩ := models_invalid next z ok
      exact ⟨i+(j+k),by omega,after_reject _ _ f (after_reject _ _ g r)⟩

variable (T : Controller R PairLane)

theorem raw_aligned : Aligned (chain (validationStage K T.start) T) := by
  intro i
  rcases i with (((j|j)|j)|j)
  · by_cases h : j.val = 0
    · right; intro b; change (if j.val = 0 then some b else none).isSome; simp [h]
    · left; intro b; change (if j.val = 0 then some b else none) = none; simp [h]
  all_goals left; intro b; rfl

theorem raw_initial (w : Word) :
    initialData (chain (validationStage K T.start) T) w = rawData w := by
  apply pair_ext
  · apply sweep_ext
    · change unpack (fun i => w.filterMap (fun b => if i.val = 0 then some b else none)) =
        startBank w
      simp [unpack,startBank,Stack.uniform]
    · have h (i : Extra) : initialData (chain (validationStage K T.start) T) w
          (.inl (.inl (.inr i))) = [] := by
        change w.filterMap (fun _ => (none : Option Bool)) = []
        simp
      simp only [h]
      rfl
  · funext i
    change w.filterMap (fun _ => (none : Option Bool)) = []
    simp
  · funext i
    change w.filterMap (fun _ => (none : Option Bool)) = []
    simp

theorem full_feed (back : Bool) (w : Word) :
    let T := validatedSuffix K back
    ∃ t ≤ validationBudget K w.length, Feeds T (validationStage K T.device.start) w t := by
  let V := validatedSuffix K back
  obtain ⟨i,a,h⟩ := raw_path K V.device.start w
  refine ⟨i,a,?_⟩
  unfold Feeds
  rw [raw_initial]
  exact h

end ATL.Encoding.Listed.Relation.StackSweep
