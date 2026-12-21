import ATL.Encoding.RelationNumeralList
import ATL.Encoding.RelationInitialSpec

namespace ATL.Encoding.Listed.Relation.VM.Numeral
open Forward Validation

def targets {k p q : Nat} (x : GameRow k p q) :=
  (fullProfiles x.menus).map x.next

def tape (x : Bare.Game) := (Streams.rows x).flatMap targets

theorem order (x : Bare.Game) :
    Streams.destinations x = binary (tape x) := by
  simp only [Streams.destinations,tape,targets,binary,List.flatMap_assoc,List.flatMap_map]
  apply congrArg (fun f => (Streams.rows x).flatMap f)
  funext u
  exact tableBlock_order u.menus u.next

theorem length (x : Bare.Game) :
    (tape x).length ≤ (Bare.bits x).length := by
  have g := Streams.split x
  rw [Unpack.parts] at g
  have e : (Streams.destinations x).length ≤ (Bare.bits x).length := by
    unfold Streams.destinations
    omega
  rw [order,size] at e
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (indexWidth_pos _)) e

def budget (N : Nat) := N*(6*N+4*N+1)+2

theorem gameBound (x : Bare.Game) (N : Nat) (h : (Bare.bits x).length ≤ N) :
    time [x.start] ≤ budget N ∧ time (tape x) ≤ budget N := by
  have e := Streams.split x
  have g := length x
  have a : 6*x.states.val+4*indexWidth x.states.val+1 ≤ 6*N+4*N+1 := by omega
  exact ⟨Nat.le_trans (bound _) (Nat.add_le_add_right
    (Nat.mul_le_mul (show [x.start].length ≤ N by simp only [List.length_cons,List.length_nil]; omega) a) _),
    Nat.le_trans (bound _) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) a) _)⟩

def side (x : Source) := Initial.keep (Prepare.prepared x)

theorem startPoint (x : Source) :
    let a := input (side x).point (side x).width
    let l := [(Consumer.image x).start]
    (Driver.localTape prog).First a (2*time l) (Local.install (ready l)) := by
  have h := Driver.localFirst _ (physical [(Consumer.image x).start])
  simp only [binary,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  exact h

theorem startDest (x : Source) :
    let a := input (side x).dest (side x).copy
    let l := tape (Consumer.image x)
    (Driver.localTape prog).First a (2*time l) (Local.install (ready l)) := by
  have h := Driver.localFirst _ (physical (tape (Consumer.image x)))
  rw [← order] at h
  exact h

end ATL.Encoding.Listed.Relation.VM.Numeral
