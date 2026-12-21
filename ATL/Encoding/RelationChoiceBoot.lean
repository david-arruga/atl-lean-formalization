import ATL.Encoding.RelationChoiceRootRows

/-! Extend the initialized tape by one slot, then emit the three root
rows. Keep a composable first-halt statement for all later blocks. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Root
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

def machine (n a c k : Nat) :=
  let T := (Preamble.machine n a c k).chain extend
  T.chain (Control.branch RootLoop.clear (fun _ => threeRows n a k)).runOn

def Printed {s : Nat} (T : Transducer s 1) (c k : Nat) (w xs : Word) :=
  ∃ d, T.FirstHalt w d ∧ T.output w d = xs ∧ (T.run w d).input = 0 ∧
    (T.run w d).head = offset c 5 w ∧ Bank c k w (T.run w d).tape 0 ∧
    T.space w d ≤ offset c 6 w

theorem Printed.append {s : Nat} {T : Transducer s 1} {xs ys : Word} {R : Routine}
    (h : Printed T c k w xs)
    (part : ∀ {u}, Bank c k w u 0 → Call I J R u u true ys) :
    Printed (T.chain R.runOn) c k w (xs ++ ys) := by
  obtain ⟨d,f,o,i,p,r,b⟩ := h
  obtain ⟨j,g,eq,word,space⟩ := OutputLoop.chain_run (part r) f i p rfl
  rw [o] at word
  exact ⟨j,g,word,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; exact r,
    Nat.le_trans (Nat.le_of_eq space) b⟩

def written (n a H : Nat) := Preamble.bits n a H ++ block n a H

theorem complete (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word, Fits n a c k w ∧
      Printed (machine n a c k) c k w (written n a (deadline k w.length)) := by
  obtain ⟨c,all⟩ := Preamble.ready n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨fit,v,hv,_,r,b,hb,out,pos,head,tape,space⟩ := all w
  have cap : Fits n a c k w := fit
  have bound := Nat.le_trans (Nat.le_of_eq space) (RootComplete.init_bound cap.old hv)
  have ready := tape.symm ▸ r
  obtain ⟨j,hj,cursor,home,loaded,o,budget⟩ := RootComplete.allocate hb pos head ready bound
  obtain ⟨s,valid⟩ := RootComplete.extended ready
  have bank := RootLoop.replace s valid List.length_replicate (Transfer.zeros _)
  have loop := branch (fun _ => threeRows n a k) (RootLoop.clearing valid)
    (threeRows_run cap bank)
  obtain ⟨d,h,eq,word,peak⟩ := OutputLoop.chain_run loop hj cursor home loaded
  rw [o,out,List.nil_append] at word
  refine ⟨cap,d,h,word,?_,?_,?_,Nat.le_trans (Nat.le_of_eq peak) budget⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · rfl
  · exact bank

theorem logSpace {f : Word → Word}
    (h : ∃ c s, ∃ T : Transducer s 1, ∀ w : Word, Printed T c k w (f w)) :
    LogSpaceMap f := by
  obtain ⟨c,s,T,all⟩ := h
  refine ⟨s,1,T,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := all w
  exact ⟨d,halt,Nat.le_trans bound (RootComplete.space_bound c w),out⟩

theorem prefix_space (M : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (Preamble.cut n a (height k w) + (block n a (height k w)).length)) := by
  obtain ⟨c,all⟩ := complete n a k
  apply logSpace (k := k)
  refine ⟨c,_,machine n a c k,fun w => ?_⟩
  rw [reductionWord,take]
  exact (all w).2

end ATL.Encoding.Listed.Relation.ChoiceGraph.Root
