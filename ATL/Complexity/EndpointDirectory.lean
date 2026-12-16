import ATL.Complexity.PrefixRow

/-! A prepared array per state, shared across temporal occurrences.
The first active player is stored at the highest live address. -/
namespace ATL.Complexity.EndpointDirectory
open Encoding ActiveMenus PrefixMachine SharedTable

structure Data (q p : Nat) where
  dirs : Vector (Array Entry) q
  labels : Vector (Vector Bool p) q
  targets : Vector (Array (Fin q)) q

variable {k q p : Nat}
def pack (d : Table q p) : Data q p :=
  ⟨d.active.map (fun xs => xs.reverse.toArray),d.labels,d.targets⟩

def get (v : Array Entry) (n : Nat) : Entry := v[n-1]?.getD ⟨0,2,by decide⟩

def config (d : Data q p) (a : Fin k → Bool) (P : Fin q → Bool) (s : Fin q)
    (m b : Nat) : Config q :=
  let v := d.dirs[s.val]
  ⟨⟨m,b,s,P s,d.targets[s.val]⟩,v.size,get v,k,ProposalStream.mask a⟩

theorem fits (u : Config q) (xs : List Entry) (suffix : List Entry)
    (h : u.dir = get (xs.reverse ++ suffix).toArray)
    (addr : ∀ x ∈ xs, x.player < u.players) : Fits u xs := by
  induction xs generalizing suffix with
  | nil => trivial
  | cons x xs ih =>
    rw [Fits]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    refine ⟨?_,addr x (by simp),ih (x :: suffix) h (fun y hy => addr y (by simp [hy]))⟩
    rw [h,get,Nat.add_sub_cancel]
    simp

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool) (s : Fin x.states.val)

theorem volume_eq : volume (D).active[s.val] = (D).targets[s.val].size := by
  rw [active,entries_eq,SharedTable.length]

theorem valid (b : Nat) (c : EndpointPair.Cursor)
    (off : b ≤ Q + (M-c.left)) (room : (D).targets[s.val].size ≤ c.left) (top : c.left ≤ M) :
    PrefixRow.Valid (config (pack D) a P s M b) c (8*M+K) (D).active[s.val] := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have depth : (D).active[s.val].length = (config (pack D) a P s M b).height := by
    simp [config,pack]
  have hs := size (D).active[s.val]
  rw [volume_eq] at hs
  refine ⟨⟨by omega,?_,?_,?_,?_⟩,?_,depth,volume_eq x s,room,top⟩
  · change K ≤ _; omega
  · rw [← depth]; omega
  · change 2*M ≤ _; omega
  · change b+(D).targets[s.val].size ≤ _; omega
  · apply fits _ _ []
    · simp [config,pack]
    · rw [active]
      intro e he
      change e.player < K
      simpa using (address _ _ e he).2.1

end ATL.Complexity.EndpointDirectory
