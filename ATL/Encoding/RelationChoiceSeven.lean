import ATL.Encoding.RelationChoiceRootTags

/-! Allocate one more marker at the state boundary. Keep the
first-halt statement composable at marker six for later tag blocks. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "L" => offset c 3 w
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors
open Questions NestedAddress
local notation "P" => offset c 6 w

theorem extend_valid (s : Bank c k w t 0) : RegisterMove.Valid c 7 w (RegisterLoop.cleared c 6 w t) := by
  intro j hj
  by_cases e : j = 6
  · subst j
    exact ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _⟩
  obtain ⟨ds,len,hold⟩ := s.valid j (by omega)
  exact ⟨ds,len,RegisterLoop.cleared_other e len hold⟩

def clear := RegisterLoop.untilTrue (InputLookup.step 1)

theorem setup (s : Bank c k w t 0) :
    let u := RegisterLoop.cleared c 6 w t
    ∃ v, Saved c k w v 0 0 ∧ Call I P clear u v true [] := by
  intro u
  have valid : RegisterMove.Valid c 7 w u := extend_valid s
  obtain ⟨ds,len,hold⟩ := valid 5 (by decide)
  have run := (ClaimInit.countdown I (by decide : 5 < 6) (by decide) valid len hold).execution
  let v := RegisterLoop.cleared c 5 w u
  have full : RegisterMove.Valid c 7 w v := by
    intro j hj
    by_cases e : j = 5
    · subst j
      exact ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _⟩
    obtain ⟨xs,sz,old⟩ := valid j hj
    exact ⟨xs,sz,RegisterLoop.cleared_other e sz old⟩
  have lower : RegisterMove.Valid c 6 w v := fun j hj => full j (by omega)
  have ready := RootLoop.ready_below s.ready lower (by
    intro x hx
    have a1 : v x = u x := BinaryCounter.frame _ _ _ _ (.inl (by unfold offset at *; omega))
    have a2 : u x = t x := BinaryCounter.frame _ _ _ _ (.inl (by unfold offset at *; omega))
    exact a1.trans a2)
  obtain ⟨xs,sz,old,e⟩ := s.address
  have keep : Stores u G xs := RegisterLoop.cleared_other (by decide) sz old
  have bank : Bank c k w v 0 :=
    ⟨ready,lower,xs,sz,RegisterLoop.cleared_other (by decide) sz keep,e⟩
  exact ⟨v,⟨bank,full,_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _,
    Transfer.zeros _⟩,quiet run⟩

def Printed {s : Nat} (T : Transducer s 1) (c k : Nat) (w xs : Word) :=
  ∃ d, T.FirstHalt w d ∧ T.output w d = xs ∧ (T.run w d).input = 0 ∧
    (T.run w d).head = offset c 6 w ∧ Saved c k w (T.run w d).tape 0 0 ∧
    T.space w d ≤ offset c 7 w

theorem Printed.append {s : Nat} {T : Transducer s 1} {xs ys : Word} {R : Routine}
    (h : Printed T c k w xs)
    (part : ∀ {u}, Saved c k w u 0 0 → Call I P R u u true ys) :
    Printed (T.chain R.runOn) c k w (xs ++ ys) := by
  obtain ⟨d,f,o,i,p,r,b⟩ := h
  obtain ⟨j,g,eq,word,space⟩ := OutputLoop.chain_run (part r) f i p rfl
  rw [o] at word
  exact ⟨j,g,word,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; exact r,
    Nat.le_trans (Nat.le_of_eq space) b⟩

def start (n a c k : Nat) := ((StateRows.machine n a c k).chain extend).chain clear.runOn

theorem initialized (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      Printed (start n a c k) c k w (StateRows.written n a (deadline k w.length)) := by
  obtain ⟨c,all⟩ := StateRows.complete n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,b,hb,o,i,p,r,bound⟩ := all w
  obtain ⟨d,f,pos,head,tape,word,peak⟩ := RootComplete.allocateAt hb i p r.valid bound
  obtain ⟨v,ready,call⟩ := setup r
  obtain ⟨j,g,eq,out,space⟩ := OutputLoop.chain_run call f pos head tape
  rw [word,o,List.append_nil] at out
  exact ⟨cap,j,g,out,by unfold start; rw [eq]; rfl,by unfold start; rw [eq]; rfl,
    by unfold start; rw [eq]; exact ready,Nat.le_trans (Nat.le_of_eq space) peak⟩

variable (M : Machine n a)

def machine (c k : Nat) := (start n a c k).chain (emit M k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      ∀ board : ClaimGame.Board n a (deadline k w.length),
        Printed (machine M c k) c k w (written M board) := by
  obtain ⟨c,all⟩ := initialized n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,fun board => h.append (fun bank => block_run M cap bank board)⟩

theorem space_bound (c : Nat) (w : Word) :
    offset c 7 w ≤ (4+7*(3*c+2))*(w.length+2).log2 := by
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have hh := LengthRegister.width_bound w.length
  unfold offset LengthNavigation.boundary widthAt
  rw [Nat.add_mul 4,Nat.mul_assoc 7,Nat.add_mul (3*c)]
  have mul := Nat.mul_le_mul_left c (show (LengthRegister.bits w.length).length + 1 ≤
    3 * (w.length+2).log2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm c 3] at mul
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (written M (M.circle (height k w) w)).length) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+7*(3*c+2),fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := (all w).2 (M.circle (height k w) w)
  refine ⟨d,halt,Nat.le_trans bound (space_bound c w),?_⟩
  change _ = (reductionWord M k w).take (written M (M.circle (height k w) w)).length
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact out

end ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags
