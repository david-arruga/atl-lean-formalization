import ATL.Complexity.RankAgreement
import ATL.Encoding.RegionPass

/-! A deliberately redundant but sequential predecessor specification.
Candidate and reply are ranks in one row. Repeated successors remain distinct. -/
namespace ATL.Complexity.RankPredecessor
open Encoding ProfileRank RankAgreement RegionPass

variable {k : Nat}

def wins (d : Menus k) (c : Fin k → Bool) (target : Nat → Bool) (i : Nat) :=
  (List.range (entries d)).all fun j => !agrees d c i j || target j

def search (d : Menus k) (c : Fin k → Bool) (target : Nat → Bool) :=
  (List.range (entries d)).any (wins d c target)

theorem wins_iff (d : Menus k) (c : Fin k → Bool) (target : Nat → Bool) (i : Joint d) :
    wins d c target (rank d i) = true ↔
      ∀ j : Joint d, (∀ a, c a = true → i a = j a) → target (rank d j) = true := by
  rw [wins,List.all_eq_true]
  constructor
  · intro h j agree
    have := h _ (List.mem_range.mpr (below d j))
    simpa [(correct d c i j).mpr agree] using this
  · intro h n mem
    obtain ⟨j,rfl⟩ := onto d n (List.mem_range.mp mem)
    cases e : agrees d c (rank d i) (rank d j) with
    | false => rfl
    | true => exact h j ((correct d c i j).mp e)

theorem search_iff (d : Menus k) (c : Fin k → Bool) (target : Nat → Bool) :
    search d c target = true ↔ ∃ i : Joint d, ∀ j : Joint d,
      (∀ a, c a = true → i a = j a) → target (rank d j) = true := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨n,m,h⟩
    obtain ⟨i,rfl⟩ := onto d n (List.mem_range.mp m)
    exact ⟨i,(wins_iff ..).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,List.mem_range.mpr (below d i),(wins_iff ..).mpr h⟩

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Mask" => Vector Bool x.players.val

def hit (w : Word) (s : Fin Q) (r : Report Q) (n : Nat) :=
  ((readIndex Q (w.drop (WordAddress.start x s+n*indexWidth Q))).map Prod.fst).any (atS r)

theorem hit_eq {w : Word} (h : decodeGame w = some x) (s : Fin Q) (r : Report Q)
    (j : Joint (x.rows s).menus) :
    hit x w s r (rank (x.rows s).menus j) = atS r ((x.rows s).next j) := by
  have a := WordAddress.read x h s j
  rw [WordAddress.address,FlatTable.offset,from_zero] at a
  rw [hit,a]
  rfl

def row (w : Word) (s : Fin Q) (c : Mask) (r : Report Q) :=
  search (x.rows s).menus (fun i => c[i.val]) (hit x w s r)

theorem predecessor {w : Word} (h : decodeGame w = some x) (s : Fin Q) (c : Mask) (r : Report Q) :
    row x w s c r = true ↔
      x.game.toModel.cpre (InputFormula.members c) (fun u => atS r u = true) s := by
  rw [row,search_iff]
  constructor
  · rintro ⟨i,good⟩
    refine ⟨fun a _ => i a,fun j agree => ?_⟩
    have e := good j (fun a z => (agree a z).symm)
    exact (hit_eq x h s r j).symm.trans e
  · rintro ⟨m,good⟩
    obtain ⟨i,ext⟩ := x.game.toModel.exists_completion _ s m
    refine ⟨i,fun j agree => ?_⟩
    rw [hit_eq x h]
    exact good j (fun a z => (agree a z).symm.trans (ext a z))

theorem bit {w : Word} (h : decodeGame w = some x) (s : Fin Q) (c : Mask) (r : Report Q) :
    row x w s c r = atS (RegionPass.next x c r) s := by
  apply Bool.eq_iff_iff.mpr
  rw [predecessor x h]
  exact (next_correct x c (r := r) (P := fun u => atS r u = true) (fun _ => Iff.rfl) s).symm

end ATL.Complexity.RankPredecessor
