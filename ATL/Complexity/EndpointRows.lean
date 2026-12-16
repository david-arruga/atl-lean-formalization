import ATL.Complexity.EndpointStep

/-! The cursor counts all remaining profiles. The running proposal
offset increases by at most the number of consumed profiles. -/
namespace ATL.Complexity.EndpointRows
open Encoding WordPath EndpointDirectory EndpointPair EndpointMachine ActiveMenus SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool)
local notation "Z" => SharedArena.emit (spec x) a P
local notation "W" => writer (pack (spec x)) a P x.game.transitionCount

theorem lengths (ss : List (Fin Q)) (b : Nat) :
    let z := SharedArena.buildRows D a P ss b
    z.first.length = z.second.length := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    simp only [SharedArena.buildRows,List.length_append,GuardedRead.edges,
      List.length_mapIdx,List.length_map,ih]

theorem total : (Z).first.length = M ∧ (Z).second.length = M := by
  have e : (Z).first.length = (Z).second.length := lengths x a P _ _
  have f := (TableBudget.size x a P).2
  rw [TableBudget.count,List.length_append] at f
  omega

theorem rows (ss : List (Fin Q)) (i b : Nat) (c : Cursor)
    (ord : ∀ j (h : j < ss.length), ss[j].val = i+j) (last : i+ss.length = Q)
    (off : b ≤ Q+(M-c.left)) (top : c.left ≤ M)
    (rem : (SharedArena.buildRows D a P ss b).first.length = c.left) :
    let z := SharedArena.buildRows D a P ss b
    ∃ n, n ≤ 10*c.left+1 ∧ Path W (8*M+K) (.load i b c) n
      (.done z.limit (fill M c z.first z.second)) := by
  induction ss generalizing i b c with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    subst i
    have := DenseArena.states x.game
    refine ⟨1,by omega,.step rfl ⟨by omega,by omega,by omega,top,by omega⟩ ?_⟩
    simp only [writer,EndpointMachine.tick,dif_neg (Nat.lt_irrefl _)]
    exact .refl _
  | cons s ss ih =>
    have si : s.val = i := ord 0 (by simp)
    subst i
    let xs := (D).active[s.val]
    let rs := (ProposalStream.run a xs).rows
    let es := rs.map fun j => (s.val,b+j)
    let fs := GuardedRead.edges (P s) s b rs (D).targets[s.val]
    let w := ProposalStream.width (ProposalStream.mask a) xs
    let t := SharedArena.buildRows D a P ss (b+w)
    let u := fill M c es fs
    have eq : es.length = fs.length := by simp [es,fs,GuardedRead.edges]
    have len : es.length = (D).targets[s.val].size := by
      rw [show es.length = rs.length from List.length_map _]
      exact GuardedRead.aligned x a s
    change (es ++ t.first).length = c.left at rem
    rw [List.length_append] at rem
    have left : u.left = c.left-es.length := (slices M c es fs eq (by omega) top).1
    have vol : volume xs = (D).targets[s.val].size := volume_eq x s
    have wid : w ≤ volume xs := (ProposalStream.widthBound _ _).2
    have v := valid x a P s b c off (by omega) top
    have h := EndpointStep.row _ _ _ _ _ _ _ xs v
    rw [List.length_cons] at last
    obtain ⟨n,l,p⟩ := ih (s.val+1) (b+w) u
      (by intro j hj; have := ord (j+1) (by simp [hj]); rw [List.getElem_cons_succ] at this; omega)
      (by omega) (by omega) (by omega) (by change t.first.length = u.left; omega)
    have cost := EndpointStep.bound xs
    refine ⟨EndpointStep.time xs+n,by omega,?_⟩
    change Path W _ _ _ (.done t.limit (fill M c (es ++ t.first) (fs ++ t.second)))
    rw [chain _ _ _ _ _ _ eq]
    exact join h p

end ATL.Complexity.EndpointRows
