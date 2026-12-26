import ATL.Encoding.GuardedBoundary
import ATL.Encoding.GuardedMatching
import ATL.Encoding.GuardedRepresentatives

/-! A row with few tests can have many legal actions. Replace the
menu at each coordinate by a list covering all patterns visible to
these tests. Repetition only increases the profile bound. -/
namespace ATL.Encoding.Guarded.Compression
variable {k p q : Nat} (r : Row k p q)

def menu (a : Fin k) := reps (r.menus a) (mentions r.program a)
def dims : Menus k := fun a => ⟨(menu r a).length,reps_pos ..⟩

def expand (j : Joint (dims r)) : Joint r.menus := fun a => (menu r a).get (j a)

def reduced : GameRow k p q :=
  ⟨r.labels,dims r,fun j => r.program.run (expand r j)⟩

def agrees (a : Fin k) (i : Fin (r.menus a).val) (j : Fin (dims r a).val) :=
  ∀ v ∈ mentions r.program a, i.val = v ↔ ((menu r a).get j).val = v

theorem cover (a : Fin k) (i : Fin (r.menus a).val) : ∃ j, agrees r a i j := by
  obtain ⟨t,m,h⟩ := reps_cover (r.menus a) (mentions r.program a) i
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨j,h⟩

theorem reverse (a : Fin k) (j : Fin (dims r a).val) : ∃ i, agrees r a i j :=
  ⟨(menu r a).get j,fun _ _ => Iff.rfl⟩

theorem step (i : Joint r.menus) (j : Joint (dims r)) (h : ∀ a, agrees r a (i a) (j a)) :
    r.expand.next i = (reduced r).next j :=
  invariant r.program (values i) (values (expand r j)) h

theorem bisimulation (hk : 0 < k) (rows : Fin q → Row k p q) :
    (game hk (fun s => (rows s).expand)).toModel.AlternatingBisimulation
      (game hk (fun s => reduced (rows s))).toModel Eq :=
  matching _ _ (fun s => agrees (rows s)) (fun _ _ => Iff.rfl)
    (fun s => cover (rows s)) (fun s => reverse (rows s)) (fun s => step (rows s))

theorem menu_length (a : Fin k) : (dims r a).val ≤ (mentions r.program a).length + 1 :=
  reps_length ..

theorem product_bound (d : Menus k) (m : Fin k → Nat) (h : ∀ a, (d a).val ≤ m a + 1) :
    entries d ≤ 2 ^ ((List.finRange k).map m).sum := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have u := ih (tailMenus d) (fun a => m a.succ) (fun a => h a.succ)
    have v := Nat.le_trans (h 0) Nat.lt_two_pow_self
    rw [entries,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,Nat.add_comm (m 0),
      Nat.pow_add]
    exact Nat.mul_le_mul u v

theorem row_bound : entries (reduced r).menus ≤ 2 ^ formulaSize r.program :=
  Nat.le_trans (product_bound (dims r) _ (menu_length r))
    (Nat.pow_le_pow_right (by decide) (mentions_le r.program))

def compact (x : Input) : Listed.Forward.Bare.Game :=
  ⟨x.players,x.atoms,x.states,x.start,fun s => reduced (x.rows s)⟩

theorem identical_states (x : Input) :
    x.model.AlternatingBisimulation (Listed.Forward.Bare.attach (compact x)).game.toModel Eq :=
  bisimulation x.players.property x.rows

theorem table_count (x : Input) :
    (Listed.Forward.Bare.attach (compact x)).game.transitionCount ≤
      2 ^ Boundary.implicitSize x := by
  let m := fun i => formulaSize (x.rows i).program
  have b (i) : entries (reduced (x.rows i)).menus ≤ 2 ^ sum m :=
    Nat.le_trans (row_bound _) (Nat.pow_le_pow_right (by decide) (local_le m i))
  rw [GameBounds.count_eq]
  have u := sum_constant (fun i => entries (reduced (x.rows i)).menus) _ b
  rw [Boundary.implicitSize,Nat.add_comm,Nat.pow_add]
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))

end ATL.Encoding.Guarded.Compression
