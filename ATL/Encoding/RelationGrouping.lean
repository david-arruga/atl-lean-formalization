import ATL.Encoding.RelationFilter
import ATL.Model.RelationProfiles

namespace ATL.Encoding.Listed.Relation.VM.Group
open FiniteCGS RelationCheck

variable {k p q : Nat} {d : Fin k → Nat}

def leader (mask : Fin k → Bool) (x : Move d) :=
  check (fun i a => mask i || (a.val == 0)) x

def agrees (mask : Fin k → Bool) (x y : Move d) :=
  check (fun i a => !(mask i) || (a == x i)) y

def collect (d : Fin k → Nat) (mask : Fin k → Bool) (f : Move d → Fin q) :=
  let all := canonical d
  (all.filter (leader mask)).map fun h => (all.filter (agrees mask h)).map f

variable (G : FiniteCGS k q p) (m : Fin k → Bool) (s : Fin q)

theorem leaders : (canonical (G.moveCount s)).filter (leader m) = G.sideProfiles m s := by
  unfold leader
  rw [distribute,sideProfiles]
  apply congrArg (profiles _)
  funext i
  cases h : m i with
  | true => simp
  | false =>
    let z : Fin (G.moveCount s i) := ⟨0,G.moves_pos s i⟩
    have e : (fun a : Fin (G.moveCount s i) => false || (a.val == 0)) = (fun a => a == z) := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff,z]
    rw [e,select]
    rfl

theorem matching (x : Profile G s) :
    (canonical (G.moveCount s)).filter (agrees m x) =
      (G.sideProfiles (fun i => !(m i)) s).map (fun y i => if m i then x i else y i) := by
  unfold agrees
  rw [distribute,sideProfiles]
  have g := transform (G.moveCount s)
    (fun i => if !(m i) then List.finRange (G.moveCount s i) else [⟨0,G.moves_pos s i⟩])
    (fun i a => if m i then x i else a)
  rw [g]
  apply congrArg (profiles _)
  funext i
  cases h : m i <;> simp [select]

theorem exactMenu :
    collect (G.moveCount s) m (G.transition s) = proposals G m s := by
  simp only [collect,leaders,proposals]
  apply congrArg (fun z => (G.sideProfiles m s).map z)
  funext x
  rw [matching,List.map_map]
  rfl

end ATL.Encoding.Listed.Relation.VM.Group
