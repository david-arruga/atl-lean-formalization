import ATL.Complexity.OpPositions
import ATL.Complexity.TreeReader

/-! A second traversal on canonical payloads. Before each token
the machine sets precisely one persistent bit at its first address. -/
namespace ATL.Complexity.IndexLoop
open Encoding Block Instructions TreeScan DecisionSeq DecisionLink TokenCall OpPositions BitTrack

abbrev reader := follow mark (lift TokenMachine.machine)
abbrev pop := lift BankPop.machine
abbrev machine := DecisionCycle.loop reader pop
def step (n : Nat) := TreeCycle.step n + 1

variable (k p : Positive)

theorem nil_of_empty {os : List (Op k.val p.val)} (e : bits os = []) : os = [] := by
  cases os with
  | nil => rfl
  | cons op ops =>
    have := (progress (token_put op (bits ops))).1
    change put op (bits ops) = [] at e
    rw [e,List.length_nil] at this
    omega

theorem loop (ops : List (Op k.val p.val)) (g : Word) (j : Nat) (m : Marks)
    (forest : Forest k.val p.val (j+1) (bits ops))
    (room : j ≤ (headWord k p g []).length) :
    let a := headWord k p g []
    let s := a ++ bits ops
    ∃ t ≤ ops.length*step s.length,
      Call machine a.length (tape m (RowBank.supplied (j+1) s)) t true s.length
        (tape (marks m (starts a.length ops)) (Machine.initialTape s)) := by
  induction ops generalizing g j m with
  | nil =>
    obtain ⟨d,r,h,_⟩ := peel forest
    contradiction
  | cons o os ih =>
    let a := headWord k p g []
    let s := a ++ bits (o :: os)
    let g' := g ++ put o []
    let u := headWord k p g' []
    let m' := BitTrack.set m a.length
    have same : s = u ++ bits os := by
      change a ++ put o (bits os) = _
      rw [OpPositions.append]
      simp [a,u,g',headWord]
    have al : a.length+(put o []).length = u.length := by
      simp [a,u,g',headWord,Nat.add_assoc]
    have sl : s.length = u.length+(bits os).length := by rw [same,List.length_append]
    obtain ⟨d,r,e,tail⟩ := peel forest
    change token k.val p.val (put o (bits os)) = some (d,r) at e
    rw [token_put] at e
    cases e
    have tok := TokenMachine.spec k p g (bits (o :: os)) (j+1)
    dsimp only at tok
    obtain ⟨t,le,l,v,x,post⟩ := tok (by rw [List.length_append]; omega)
    have h : token k.val p.val (bits (o :: os)) = some (arity o,bits os) := token_put ..
    obtain ⟨head,rfl⟩ := post _ _ h
    change l+(bits os).length = s.length at head
    have cursor : l = u.length := by omega
    rw [h,cursor,show j+1+arity o = j+arity o+1 by omega] at x
    have first := pass (BitTrack.write m (RowBank.supplied (j+1) s) a.length)
      (BitTrack.call m' x)
    have y := BankPop.pop (j+arity o) u (bits os)
    rw [← same] at y
    have c := BitTrack.call m' y
    have ar := (progress h).2
    have w := width o
    change j ≤ a.length at room
    have cap : 1+t+1+BankPop.ticks (j+arity o) u.length+1 ≤ step s.length := by
      change t ≤ TokenMachine.ticks s.length at le
      unfold step BankPop.ticks TreeCycle.step
      omega
    change ∃ t ≤ (o :: os).length*step s.length, Call machine a.length (tape m (RowBank.supplied (j+1) s)) t true s.length (tape (marks m (starts a.length (o :: os))) (Machine.initialTape s))
    rw [List.length_cons,Nat.succ_mul os.length,starts,marks,al]
    by_cases z : j+arity o = 0
    · rw [z] at tail first c cap
      have empty := (show ∀ {w : Word}, Forest k.val p.val 0 w → w = [] from by intro w f; cases f; rfl) tail
      have nil := nil_of_empty k p empty
      rw [BankStart.empty] at c
      have eq : u.length = s.length := by rw [empty,List.length_nil] at sl; omega
      have fin := DecisionCycle.done first c
      rw [eq] at fin cap
      rw [show marks m' (starts u.length os) = m' by rw [nil,starts,marks]]
      exact ⟨_,by omega,fin⟩
    · obtain ⟨i,z⟩ := Nat.exists_eq_succ_of_ne_zero z
      rw [z] at tail first c cap
      have recRun := ih g' i m' tail (by change i ≤ u.length; omega)
      change ∃ t ≤ os.length*step (u ++ bits os).length, Call machine u.length (tape m' (RowBank.supplied (i+1) (u ++ bits os))) t true (u ++ bits os).length (tape (marks m' (starts u.length os)) (Machine.initialTape (u ++ bits os))) at recRun
      rw [← same] at recRun
      obtain ⟨b,lb,y⟩ := recRun
      exact ⟨_,by change _ ≤ os.length*step s.length+step s.length; omega,DecisionCycle.again first c y⟩

end ATL.Complexity.IndexLoop
