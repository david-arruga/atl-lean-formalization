import ATL.Encoding.SignatureCounting
import ATL.Encoding.ListedSetSize
import ATL.Encoding.ArrivalBareComparison

namespace ATL.Encoding.Listed.Signature

open Forward.Bare
variable (q p : Block.Positive) (v : Vector Bool p.val)

def one : Block.Positive := ⟨1,by decide⟩

/-- All states loop. Both representations carry exactly the same label. -/
def game : Forward.Bare.Game :=
  ⟨one,p,q,⟨0,q.property⟩,fun s => ⟨v,fun _ => one,fun _ => s⟩⟩

def listed : Source :=
  ⟨one,p,q,⟨0,q.property⟩,fun s => ⟨v,fun _ => [[s]],fun _ => by simp⟩,
    .atom ⟨0,p.property⟩⟩

theorem legal : (listed q p v).Valid := by
  change ∀ s : Fin q.val, (Row.mk v (fun _ : Fin one.val => [[s]]) (fun _ => by simp)).Valid
  intro s j
  have pick (a : Fin one.val) : ([[s]] : List (List (Fin q.val))).get (j a) = [s] :=
    List.mem_singleton.mp (List.get_mem [[s]] (j a))
  refine ⟨s,fun t => ?_⟩
  change (∀ a, t ∈ ([[s]] : List (List (Fin q.val))).get (j a)) ↔ t = s
  simp only [pick,List.mem_singleton]
  exact ⟨fun h => h ⟨0,one.property⟩, fun h _ => h⟩

theorem reduced : Sets.Reduced (listed q p v) := by
  change ∀ s : Fin q.val, ∀ _ : Fin one.val, Sets.Simple [[s]]
  intro s a
  simp [Sets.Simple]

theorem set_size : Sets.size (listed q p v) = 2*q.val := by
  rw [Sets.size,Sets.count_eq _ (reduced q p v)]
  have row (s : Fin (listed q p v).states.val) : ((listed q p v).rows s).weight = 1 := by
    change mass [[s]] + 0 = 1
    rfl
  simp [Source.memberships,Source.total,row,List.map_const',List.sum_replicate_nat,
    Nat.two_mul,show (listed q p v).states = q by rfl]

theorem game_size : q.val + (attach (game q p v)).game.transitionCount = 2*q.val := by
  rw [GameBounds.count_eq]
  have row (s : Fin (game q p v).states.val) : entries ((game q p v).rows s).menus = 1 := rfl
  simp [attach,row,List.map_const',List.sum_replicate_nat,Nat.two_mul,
    show (game q p v).states = q by rfl]

end ATL.Encoding.Listed.Signature
