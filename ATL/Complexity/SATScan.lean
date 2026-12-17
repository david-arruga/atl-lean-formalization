import ATL.Complexity.SATPending

/-! Run the existing token loop up to the first empty bank. A suffix
can follow the forest and no end-of-input check consumes that suffix. -/
namespace ATL.Complexity.SATScan
open Encoding Block Instructions OpPositions TreeScan DecisionLink DecisionSeq TokenCall
open RowBank SATPending

variable (k p : Positive)

theorem loop (os : List (Op k.val p.val)) (g r : Word) (j : Nat)
    (forest : Forest k.val p.val (j+1) (bits os))
    (room : j ≤ (headWord k p g []).length) :
    let a := headWord k p g []
    let s := a ++ (bits os ++ r)
    ∃ t ≤ os.length * TreeCycle.step s.length,
      Call TreeCycle.loop a.length (supplied (j+1) s) t true
        (s.length-r.length : Nat) (Machine.initialTape s) := by
  induction os generalizing g j with
  | nil =>
    obtain ⟨_,_,e,_⟩ := peel forest
    contradiction
  | cons o os ih =>
    let a := headWord k p g []
    let s := a ++ (bits (o :: os) ++ r)
    let g' := g ++ put o []
    let u := headWord k p g' []
    let v := bits os ++ r
    have e : bits (o :: os) ++ r = put o v := by
      change put o (bits os) ++ r = _
      rw [OpPositions.append o (bits os),List.append_assoc,OpPositions.append o v]
    have same : s = u ++ v := by
      unfold s
      rw [e,OpPositions.append o v]
      simp [a,u,g',headWord]
    have al : a.length+(put o []).length = u.length := by
      simp [a,u,g',headWord,Nat.add_assoc]
    have sl : s.length = u.length+v.length := by rw [same,List.length_append]
    have tok := TokenMachine.spec k p g (bits (o :: os) ++ r) (j+1)
    dsimp only at tok
    obtain ⟨t,le,l,vv,path,post⟩ := tok (by rw [List.length_append]; omega)
    have h : token k.val p.val (bits (o :: os) ++ r) = some (arity o,v) := by
      rw [e,token_put]
    obtain ⟨head,rfl⟩ := post _ _ h
    change l+v.length = s.length at head
    have cursor : l = u.length := by omega
    rw [h,cursor,show j+1+arity o = j+arity o+1 by omega] at path
    have pop := BankPop.pop (j+arity o) u v
    rw [← same] at pop
    have ar := (progress h).2
    have w := width o
    change j ≤ a.length at room
    have cap : t+1+BankPop.ticks (j+arity o) u.length+1 ≤ TreeCycle.step s.length := by
      change t ≤ TokenMachine.ticks s.length at le
      unfold BankPop.ticks TreeCycle.step
      omega
    have tail := peelOp forest
    change ∃ t ≤ (o :: os).length * TreeCycle.step s.length,
      Call TreeCycle.loop a.length (supplied (j+1) s) t true
        (s.length-r.length : Nat) (Machine.initialTape s)
    rw [List.length_cons,Nat.succ_mul]
    cases z : j+arity o with
    | zero =>
      rw [z] at tail path pop cap
      have empty := (show ∀ {w}, Forest k.val p.val 0 w → w = [] from by
        intro w f; cases f; rfl) tail
      have endAt : s.length-r.length = u.length := by
        unfold v at sl
        rw [empty,List.nil_append] at sl
        omega
      rw [BankStart.empty] at pop
      rw [endAt]
      exact ⟨_,by omega,DecisionCycle.done path pop⟩
    | succ i =>
      rw [z] at tail path pop cap
      have recRun := ih g' i tail (by change i ≤ u.length; omega)
      change ∃ t ≤ os.length * TreeCycle.step (u ++ v).length,
        Call TreeCycle.loop u.length (supplied (i+1) (u ++ v)) t true
          ((u ++ v).length-r.length : Nat) (Machine.initialTape (u ++ v)) at recRun
      rw [← same] at recRun
      obtain ⟨b,lb,y⟩ := recRun
      exact ⟨_,by omega,DecisionCycle.again path pop y⟩

abbrev reader := follow BankPush.machine TreeCycle.loop

theorem subtree (g r : Word) (f : InputFormula k.val p.val) :
    let a := headWord k p g []
    let s := a ++ putTree f r
    ∃ t ≤ 42*(s.length+3)^5, Call reader a.length (Machine.initialTape s)
      t true (s.length-r.length : Nat) (Machine.initialTape s) := by
  let a := headWord k p g []
  let s := a ++ putTree f r
  have e : bits (code f) = putTree f [] := same_bits ..
  have forest : Forest k.val p.val (0+1) (bits (code f)) := by
    rw [e]
    exact .cons f .nil
  obtain ⟨t,le,body⟩ := loop k p (code f) g r 0 forest (Nat.zero_le _)
  rw [e,← putTree_append,List.nil_append] at body le
  have init := BankPush.push 0 a (putTree f r)
  rw [BankStart.empty] at init
  have len : s.length = a.length + (f.payloadBits (indexWidth p.val) + r.length) := by
    rw [show s = a ++ putTree f r by rfl,List.length_append,putTree_length]
  have nodes := nodes_le_payload f (indexWidth p.val)
  rw [code_length] at le
  change t ≤ f.decode.nodeCount * TreeCycle.step s.length at le
  have bound := Nat.le_trans le (Nat.mul_le_mul_right _ (show f.decode.nodeCount ≤ s.length+1 by omega))
  refine ⟨_,Nat.le_trans ?_ (TreeReader.bound s.length),pass init body⟩
  omega

end ATL.Complexity.SATScan
