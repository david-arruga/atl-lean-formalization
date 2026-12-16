import ATL.Complexity.RowStep

/-! The two streams are filled together. The induction permits any
frame contents on arrival and passes the actual frames to the tail. -/
namespace ATL.Complexity.RowTrace
open Encoding WordPath EndpointDirectory EndpointPair RowWriter ActiveMenus SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
variable (a : Fin x.players.val → Bool) (z : RegionProgram.State)
  (mode : StrategicJob.Mode) (N : Nat) (h : GuardCode.Ready x.states.val N z mode)
local notation "P" => StrategicJob.guard Q z mode
local notation "W" => machine (pack (spec x)) a z mode x.game.transitionCount
local notation "Cap" => NextScheduler.bound K Q M N
include h

theorem rows (ss : List (Fin Q)) (i b : Nat) (c : Cursor) (frames : PrefixMachine.Stack)
    (ord : ∀ j (h : j < ss.length), ss[j].val = i+j) (last : i+ss.length = Q)
    (off : b ≤ Q+(M-c.left)) (top : c.left ≤ M)
    (rem : (SharedArena.buildRows D a P ss b).first.length = c.left) :
    let z := SharedArena.buildRows D a P ss b
    ∃ n, n ≤ 108*c.left+1 ∧ Path W (Cap) (.load i b c frames) n
      (.done z.limit (fill M c z.first z.second)) := by
  induction ss generalizing i b c frames with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    subst i
    have := DenseArena.states x.game
    unfold NextScheduler.bound
    refine ⟨1,by omega,.step rfl ⟨by omega,by omega,by omega,top,by omega⟩ ?_⟩
    simp only [machine,tick,dif_neg (Nat.lt_irrefl _)]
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
    obtain ⟨r,lr,uFrames,pr⟩ := RowStep.path _ _ z mode _ _ _ _ frames h
      (B := Cap) (by unfold NextScheduler.bound; omega) (by unfold NextScheduler.bound; omega) xs v
    rw [List.length_cons] at last
    obtain ⟨n,l,p⟩ := ih (s.val+1) (b+w) u uFrames
      (by intro j hj; have := ord (j+1) (by simp [hj]); rw [List.getElem_cons_succ] at this; omega)
      (by omega) (by omega) (by omega) (by change t.first.length = u.left; omega)
    refine ⟨r+n,by omega,?_⟩
    change Path W _ _ _ (.done t.limit (fill M c (es ++ t.first) (fs ++ t.second)))
    rw [chain _ _ _ _ _ _ eq]
    exact join pr p


theorem path (u : IndexKernel.Input) (frames : PrefixMachine.Stack) :
    let y := SharedArena.emit D a P
    ∃ n ≤ 108*M+1, Path W (Cap) (.load 0 Q ⟨u,M⟩ frames) n
      (.done y.limit (fill M ⟨u,M⟩ y.first y.second)) :=
  rows x a z mode N h (List.finRange Q) 0 Q ⟨u,M⟩ frames (by simp) (by simp)
    (by simp) (Nat.le_refl _) (EndpointRows.total x a P).1

end ATL.Complexity.RowTrace
