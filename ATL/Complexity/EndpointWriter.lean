import ATL.Complexity.EndpointRows

/-! The writer runs without a list of profiles, ranks or edges.
Only the two endpoint banks and the final vertex count pass to
the graph programs. The caller supplies the table volume. -/
namespace ATL.Complexity.EndpointWriter
open Encoding WordPath EndpointDirectory EndpointPair EndpointMachine ActiveMenus SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool)
local notation "Z" => SharedArena.emit (spec x) a P
local notation "W" => writer (pack (spec x)) a P x.game.transitionCount

structure Output where
  limit : Nat
  mem : IndexKernel.Input

variable {k q p : Nat}
def run (d : Data q p) (mask : Fin k → Bool) (guard : Fin q → Bool)
    (m : Nat) (u : IndexKernel.Input) : Output :=
  match execute (writer d mask guard m) (10*m+1) (.load 0 q ⟨u,m⟩) with
  | .done b c => ⟨b,c.mem⟩
  | _ => ⟨0,u⟩

variable (u : IndexKernel.Input)
local notation "R" => run (pack (spec x)) a P x.game.transitionCount u

theorem path :
    ∃ n, n ≤ 10*M+1 ∧ Path W (8*M+K) (.load 0 Q ⟨u,M⟩) n
      (.done (Z).limit (fill M ⟨u,M⟩ (Z).first (Z).second)) :=
  EndpointRows.rows x a P (List.finRange Q) 0 Q ⟨u,M⟩ (by simp) (by simp)
    (by simp) (Nat.le_refl _) (EndpointRows.total x a P).1

theorem result :
    (R) = ⟨(Z).limit,(fill M ⟨u,M⟩ (Z).first (Z).second).mem⟩ := by
  obtain ⟨_,l,h⟩ := path x a P u
  rw [run,stops h rfl l]

theorem outside (j : Nat) (h : j = 0 ∨ 2*M < j) :
    EndpointSlice.atSlot (R).mem j = EndpointSlice.atSlot u j := by
  rw [result]
  obtain ⟨f,g⟩ := EndpointRows.total x a P
  exact (slices M ⟨u,M⟩ _ _ (f.trans g.symm) (Nat.le_of_eq f) (Nat.le_refl _)).2.2.2
    j (by simp only [Protected]; omega)

theorem holds :
    let z := Z
    let h := (SharedGraph.ready x).valid a P
    (R).limit = z.limit ∧ EndpointBanks.Holds (R).mem
      (SparseGraph.bounded z.limit (z.first ++ z.second) h.endpoints) := by
  rw [result]
  obtain ⟨f,g⟩ := EndpointRows.total x a P
  exact ⟨rfl,EndpointSlice.bounded _ _ _ (full u M _ _ f g)⟩

end ATL.Complexity.EndpointWriter
