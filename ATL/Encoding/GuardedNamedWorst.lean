import ATL.Encoding.GuardedWorst

/-! REP-005(2). Consecutive names form a subclass of the general
menu representation at exactly the same printed size. This gives
the same optimal uniform entry count for arbitrary names. -/
namespace ATL.Encoding.Guarded.Minimum
open Sparse

def interval (d : Block.Positive) : Menu :=
  ⟨List.range d.val,by rw [List.length_range]; exact d.property,List.nodup_range⟩

def named (x : Input) : Source :=
  ⟨x.players,x.atoms,x.states,x.start,fun s =>
    ⟨(x.rows s).labels,fun a => interval ((x.rows s).menus a),(x.rows s).program⟩⟩

theorem same_size (x : Input) : printed (named x) = Boundary.implicitSize x := rfl

theorem same_game (x : Input) :
    x.model.AlternatingBisimulation (model (named x).rows) Eq := by
  refine Compression.matching _ _ (fun _ _ i j => i.val = j.val) (fun _ _ => Iff.rfl) ?_ ?_ ?_
  · intro s a i
    exact ⟨⟨i.val,List.mem_range.mpr i.isLt⟩,rfl⟩
  · intro s a j
    exact ⟨⟨j.val,List.mem_range.mp j.property⟩,rfl⟩
  · intro s i j e
    exact congrArg (fun v => choose v (x.rows s).program.fallback (x.rows s).program.rules)
      (funext e)

theorem named_worst (s m : Nat) (h : 2 ≤ s) :
    (∀ x : Source, printed x = s → Fits x.players.property (model x.rows) m) ↔
      cap s ≤ m := by
  constructor
  · intro all
    exact (worst s m h).mp (fun x e => lift (same_game x) (all (named x) ((same_size x).trans e)))
  · intro a x eq
    exact mono (sparse x) (eq.symm ▸ a)

end ATL.Encoding.Guarded.Minimum
