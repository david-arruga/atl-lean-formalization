import ATL.Complexity.ClaimSize
import ATL.Complexity.RootLoop

/-! From blank tape through the last root successor, with one extra marker. -/
namespace ATL.Complexity.RootComplete
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimInit OutputLoop LiveTarget

variable {n a k c r b : Nat} {w : Word} {t : Tape} {M : Transducer r 1}

/-- The earlier logarithmic estimate alone would not establish freshness.
Carry the actual allocation boundary through the silent clock computations. -/
theorem init_bound (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (first : (ClaimInit.machine c k).FirstHalt w b) :
    (ClaimInit.machine c k).space w b ≤ offset c 5 w := by
  obtain ⟨base,powers⟩ := ClockBase.capacity n a k w.length
  obtain ⟨v,hv,pos,head,p,_,bound⟩ := ClockPower.powers
    (ClockBase.loaded (c := c) w (by decide : 0 < 4) (Nat.lt_of_le_of_lt base cap))
    (e := k) (fun i le => Nat.lt_of_le_of_lt (powers i le) cap)
  obtain ⟨u,run,holds⟩ := ClockRound.convert 0 p
  obtain ⟨j,hj,eq,_,peak⟩ := run.chain_run hv pos head rfl
  obtain ⟨reset,_⟩ := ClaimInit.clear (ClaimInit.after_deadline p holds)
  obtain ⟨d,h,_,_,space⟩ := reset.chain_run hj (by rw [eq]; rfl) (by rw [eq]; rfl)
    (by rw [eq]; rfl)
  rw [firstHalt_unique _ first h]
  exact Nat.le_trans (Nat.le_of_eq (space.trans peak)) bound

theorem extended (ready : Ready c k w t 0 0) :
    let u := RegisterLoop.cleared c 5 w t
    Ready c k w u 0 0 ∧ Valid c 6 w u := by
  have valid : Valid c 6 w (RegisterLoop.cleared c 5 w t) := by
    intro j lt
    by_cases h : j = 5
    · subst j
      exact ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _⟩
    obtain ⟨ds,len,hold⟩ := ready.counters.valid j (by omega)
    exact ⟨ds,len,RegisterLoop.cleared_other h len hold⟩
  refine ⟨RootLoop.ready_below ready valid ?_,valid⟩
  intro x hx
  exact BinaryCounter.frame _ _ _ _ (.inl (by unfold offset at *; omega))

theorem allocateAt {j : Nat} (first : M.FirstHalt w b) (pos : (M.run w b).input = 0)
    (head : (M.run w b).head = offset c j w)
    (valid : Valid c (j+1) w (M.run w b).tape)
    (bound : M.space w b ≤ offset c (j+1) w) :
    let N := M.chain extend
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = 0 ∧ (N.run w d).head = offset c (j+1) w ∧
      (N.run w d).tape = RegisterLoop.cleared c (j+1) w (M.run w b).tape ∧
      N.output w d = M.output w b ∧ N.space w d ≤ offset c (j+2) w := by
  obtain ⟨ds,len,hold⟩ := valid j (Nat.lt_succ_self _)
  have old : layout (offset c j w) ds (M.run w b).tape = (M.run w b).tape := hold
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left M extend) rfl first b (Nat.le_refl _)
  have entry : (M.chain extend).run w b =
      relabel (rightLabel r) (cell (0 : Position w) extend.start
        (offset c j w) (M.run w b).tape) := by
    rw [eq]
    have stop := first.1
    unfold Halted at stop
    unfold relabel leftLabel
    rw [if_pos stop,pos,head]
    rfl
  have path := Adjacent.append (0 : Position w) (offset c j w) (M.run w b).tape ds
    (fun x hx => M.blank_outside w b x (Nat.le_trans bound (by rw [stride c j]; rwa [len] at hx)))
  rw [ScratchBlock.pair,old,len,← stride c j w] at path
  have transfer := path.transfer (chain_right M extend) (by
    intro e
    have ne := congrArg (fun x => x.control.val) e
    change 0 = 10 at ne
    contradiction)
  obtain ⟨u,_,last,o,budget⟩ := transfer.realize entry
  have halt : (M.chain extend).Halted w u := by
    unfold Halted
    rw [last]
    simp [relabel,cell,chain,rightLabel,extend]
    rfl
  obtain ⟨d,le,h⟩ := LengthNavigation.earliest u halt
  obtain ⟨fr,fo⟩ := (M.chain extend).frozen h.1 le
  refine ⟨d,h,?_,?_,?_,fo.symm.trans (o.trans oe),?_⟩
  · rw [← fr,last]; rfl
  · rw [← fr,last]; rfl
  · rw [← fr,last]; rfl
  · have := (M.chain extend).space_mono (w := w) le
    rw [stride c (j+1)]
    refine Nat.le_trans this (Nat.le_trans budget (Nat.max_le.mpr ⟨?_,?_⟩))
    · rw [sz]; omega
    · exact Nat.le_refl _

theorem allocate (first : M.FirstHalt w b) (pos : (M.run w b).input = 0)
    (head : (M.run w b).head = offset c 4 w)
    (ready : Ready c k w (M.run w b).tape 0 0)
    (bound : M.space w b ≤ offset c 5 w) :
    let N := M.chain extend
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
      (N.run w d).tape = RegisterLoop.cleared c 5 w (M.run w b).tape ∧
      N.output w d = M.output w b ∧ N.space w d ≤ offset c 6 w :=
  allocateAt first pos head ready.counters.valid bound

theorem space_bound (c : Nat) (w : Word) :
    offset c 6 w ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have hh := LengthRegister.width_bound w.length
  unfold offset LengthNavigation.boundary widthAt
  rw [Nat.add_mul 4,Nat.mul_assoc 6,Nat.add_mul (3*c)]
  have mul := Nat.mul_le_mul_left c (show (LengthRegister.bits w.length).length + 1 ≤
    3 * (w.length+2).log2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm c 3] at mul
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

def machine (D : Machine n a) (c k : Nat) :=
  ((RootRow.machine n a c k).chain extend).chain (RootLoop.start D k).runOn

/-- One finite machine for all inputs. After allocation the loop visits no
new work cell. The next row has not yet started. -/
theorem after_row (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let E := (RootRow.machine n a c k).chain extend
      let N := machine D c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ v j d, I.FirstHalt w v ∧ E.FirstHalt w j ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take
          (RootTarget.start n a H + rootCount n a H * indexWidth (stateCount n a H)) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = RegisterLoop.cleared c 4 w
          (RegisterLoop.cleared c 5 w (I.run w v).tape) ∧
        Bank c k w (N.run w d).tape 0 ∧ N.space w d = E.space w j ∧
        N.space w d ≤ offset c 6 w ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := RootRow.before_successors D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,b,hv,hb,out,pos,head,tape,ready,space,_⟩ := all w
  have bound := Nat.le_trans (Nat.le_of_eq space) (init_bound cap hv)
  obtain ⟨j,hj,cursor,home,loaded,o,budget⟩ := allocate hb pos head ready bound
  obtain ⟨s,valid⟩ := extended ready
  obtain ⟨loop,bank⟩ := RootLoop.start_run D cap s valid
  obtain ⟨d,h,eq,word,peak⟩ := chain_run loop hj cursor home loaded
  rw [o,out] at word
  have cost := Nat.le_trans (Nat.le_of_eq peak) budget
  refine ⟨cap,v,j,d,hv,hj,h,word.trans (RootSuccessors.after_root D k w).symm,?_,?_,?_,?_,peak,
    cost,Nat.le_trans cost (space_bound c w)⟩
  all_goals unfold machine; rw [eq]; simp only [cell]
  · rw [tape]
  · exact bank

/-- Cross-check both cuts against the independent whole-game size calculation.
Neither use of List.take can silently truncate the requested prefix. -/
theorem prefix_lengths (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let d := indexWidth (stateCount n a H)
    let L := RootTarget.start n a H
    let word := streamedWord D k w
    (word.take (L+d)).length = L+d ∧
    (word.take (L+rootCount n a H*d)).length = L+rootCount n a H*d ∧
    L+d < L+rootCount n a H*d ∧ L+rootCount n a H*d < word.length := by
  intro H d L word
  have large : 2 ≤ rootCount n a H := by
    have hn : 1 ≤ n := Nat.zero_lt_of_lt D.start.isLt
    have hw : 2 ≤ Circular.width H := by unfold Circular.width; omega
    exact Nat.le_trans (show 2 ≤ 2*(3*1) by decide)
      (Nat.mul_le_mul hw (Nat.mul_le_mul (by omega) hn))
  have small : L+d < L+rootCount n a H*d := by
    have h := Nat.mul_le_mul_right d large
    have pos : 0 < d := indexWidth_pos _
    omega
  have full : L+rootCount n a H*d < word.length := by
    have sz : word.length = 29 + 5*stateCount n a H + d + entryCount n a H * (1+d) := by
      unfold word
      rw [streamedWord_eq]
      exact word_length D (D.circle H w)
    have le := Nat.mul_le_mul_right (1+d)
      (show rootCount n a H ≤ entryCount n a H by unfold entryCount; omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    unfold L RootTarget.start RootRow.start
    unfold d at *
    omega
  rw [List.length_take,List.length_take,Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans small full)),
    Nat.min_eq_left (Nat.le_of_lt full)]
  exact ⟨rfl,rfl,small,full⟩

/-- The reduction's resource predicate applied to the canonical prefix only.
The suffix of the table and the formula are outside this map. -/
theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w =>
      let H := deadline k w.length
      (encodeGame (instanceAt D k w)).take
        (RootTarget.start n a H + rootCount n a H * indexWidth (stateCount n a H))) := by
  obtain ⟨c,all⟩ := after_row D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,_,d,_,_,halt,out,_,_,_,_,_,_,space⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,space,out⟩

end ATL.Complexity.RootComplete
