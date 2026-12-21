import ATL.Encoding.RelationPipelineReady

/-! A clock in raw comparison bits. All powers with variable exponent
are in the earlier preparation and scale, with a fixed player cap. -/
namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Validation

def rest (N : Nat) :=
  RepeatCount.time N N+1 +
    (2*(Sweep.size N+1)+1 +
      (N*N*(Sweep.budget N+2)+(2*(Nest.readCost N+1)+1)+1+
        (2*(VM.budget N+1)+1+2*VM.budget N)))

def budget (K B : Nat) := Indexed.budget K B+1+rest (scale K B)

theorem bound (K : Nat) (back : Bool) (z : Instance) (cap : z.left.players.val ≤ K) :
    remaining back z ≤ rest (scale K (pair.bits z).length) := by
  let N := scale K (pair.bits z).length
  obtain ⟨a,b⟩ := Relation.both z
  have len : (pair.bits z).length ≤ N := Nat.le_add_right ..
  have hq := Nat.le_trans a.states len
  have hr := Nat.le_trans b.states len
  have hx : ∀ i, Fits ((Initial.left z).menu i) N := fitsMenu _ _ _ _ cap a
  have hy : ∀ j, Fits ((Initial.right z).menu j) N := fitsMenu _ _ _ _ cap b
  have g : (x z).length ≤ Sweep.size N := Sweep.size_le hq hx
  have h : (y z).length ≤ Sweep.size N := Sweep.size_le hr hy
  have d : turnTime (x z) (y z) ≤ 2*(Sweep.size N+1) :=
    Nat.max_le.mpr ⟨by omega,by omega⟩
  have m := Nat.mul_le_mul (Nat.mul_le_mul hq hr)
    (Nat.add_le_add_right (Sweep.bound back hq hr hx hy) 2)
  have f : Cell.readTime (z.left.start,z.point) ≤ Nest.readCost N :=
    Nest.read_le false hr (Nat.le_trans (Nat.le_of_lt z.left.start.isLt) hq)
      (Nat.le_trans (Nat.le_of_lt z.point.isLt) hr)
  have c := Nat.mul_le_mul (show 4*z.states.val+4 ≤ 4*N+4 by omega) hq
  obtain ⟨e,v⟩ := VM.sizes z back K cap
  change steps z back ≤ VM.budget N at v
  change _ ≤ rest N
  unfold remaining menusTime stagesTime Stages.cost loadTime rest RepeatCount.time RepeatCount.ticks
  omega

theorem first (K : Nat) (back : Bool) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧ (machine K back).First (start K back w) t (target K back w) := by
  obtain ⟨i,a,h⟩ := Indexed.first K w
  have g : ∃ n, n ≤ rest (scale K w.length) ∧
      (machine K back).First (tick (.group (Indexed.target K w))) n (target K back w) := by
    have e : Indexed.stopped (Indexed.target K w) := h.stop
    rw [tick,if_pos e]
    unfold Indexed.target target
    cases t : permitted K w with
    | none => exact ⟨0,Nat.zero_le _,Driver.immediate _ _ rfl⟩
    | some z =>
      obtain ⟨rfl,c,_⟩ := (permitted_iff ..).mp t
      exact ⟨_,bound K back z c,resume K back z⟩
  obtain ⟨n,b,v⟩ := g
  exact ⟨i+1+n,by unfold budget; omega,h.thenRun (machine K back) State.group groupLink (fun _ => rfl) v⟩

end ATL.Encoding.Listed.Relation.VM.Pipeline
