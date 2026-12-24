import ATL.Encoding.ListedProjectComparison
import ATL.Encoding.ListedProjectExpandActive

/-! REP-004. These checks test sufficient pricing assumptions and a limit
of the literal arrival construction. They do not assign an input model to
LMO08. Run separately with lake env lean checks/Rep004Acceptance.lean. -/

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Forward

/-- Transfer to a proposed size Z, with a uniform multiplier c. -/
private theorem priced_transfer (g : Bare.Game) (c Z : Nat) (hc : 0 < c)
    (hu : Measure.units (Bare.attach g) ≤ c*Z)
    (hm : (Bare.attach g).game.transitionCount ≤ Z)
    (hk : g.players.val * (3+indexWidth (Bare.table g).states.val) ≤ 4*c*Z) :
    Expand.Full.duration g ≤ 1232*c^3*Z^3 := by
  rw [Nat.mul_assoc 1232, ← Nat.mul_pow]
  apply Expand.Full.priced g (c*Z) hu
  rw [Nat.mul_right_comm, Nat.pow_two, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4]
  exact Nat.mul_le_mul hk (Nat.le_trans hm (Nat.le_mul_of_pos_left _ hc))

/-- Retain the polynomial dependence on the alphabet before taking powers. -/
private theorem reverse_labels (x : Source) (ok : x.Valid) (red : Sets.Reduced x) (c : Nat) (hc : 0 < c)
    (hp : x.atoms.val ≤ 2^(c*Sets.size x)) :
    Model.Reader.time x ≤ 2^((1+6*c)*Sets.size x+24) := by
  let S := Sets.size x
  let n := 2^(c*S)
  have he : x.memberships ≤ S := by
    unfold S Sets.size
    rw [Sets.count_eq _ red]
    omega
  have hn : S < n := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left S hc) Nat.lt_two_pow_self
  have u : Model.units x ≤ 2*n := by
    change x.atoms.val ≤ n at hp
    have eq : Model.units x = S+x.atoms.val := by simp [S, Model.units, Sets.size, Sets.count_eq _ red]
    omega
  have lim : Model.radius (Model.units x) ≤ 2^(5+c*S+c*S) := by
    rw [Model.radius, Nat.pow_add, Nat.pow_add]
    change _ ≤ 32*n*n
    apply Nat.le_trans (Nat.mul_le_mul (show Model.units x + 1 ≤ 3*n by omega)
      (show Model.units x + 8 ≤ 10*n by omega))
    rw [Nat.mul_mul_mul_comm]
    rw [Nat.mul_assoc 32]
    exact Nat.mul_le_mul_right _ (by decide)
  apply Nat.le_trans (Model.onLists x ok)
  apply Nat.le_trans (Nat.mul_le_mul (show 384 ≤ 2^9 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) he) lim) lim) lim))
  simp only [← Nat.pow_add]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 6]
  change 2^_ ≤ 2^(S + 6*(c*S)+24)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One simultaneous binary choice per player is sufficient for the
profile hypothesis. The alphabet still needs a bound. -/
private theorem simultaneous (g : Bare.Game) (a : Nat)
    (hk : 2^g.players.val ≤ (Bare.attach g).game.transitionCount)
    (hp : g.atoms.val ≤ a*(g.states.val+(Bare.attach g).game.transitionCount)) :
    Expand.Full.duration g ≤ 1232*((a+3)*(g.states.val+(Bare.attach g).game.transitionCount))^3 := by
  let m := (Bare.attach g).game.transitionCount
  let H := g.states.val+m
  let w := indexWidth H
  have pos : 0 < H := Nat.add_pos_left g.states.property _
  have small : m ≤ H := Nat.le_add_left _ _
  have k : g.players.val ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans hk (Nat.le_trans small (indexWidth_fits H)))
  have width : w ≤ H := (Model.width_le H pos).1
  have sq : w*w ≤ 8*H := by
    rw [← Nat.pow_two]
    apply Nat.le_trans _ (Active.digits H pos)
    rw [Nat.pow_succ _ 2]
    exact Nat.le_mul_of_pos_right _ (indexWidth_pos _)
  have f : g.players.val*(3+w) ≤ 11*H := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ k)
    rw [Nat.mul_add]; omega
  have hh : (Bare.table g).states.val = H := Forward.states (Bare.attach g)
  change g.atoms.val ≤ a*H at hp
  have scale : (a+3)*H = a*H+3*H := Nat.add_mul ..
  rw [Nat.mul_pow, ← Nat.mul_assoc]
  apply priced_transfer g (a+3) H (by omega) _ small
  · rw [hh]
    exact Nat.le_trans f (by rw [Nat.mul_assoc]; omega)
  · change g.players.val+g.atoms.val+g.states.val+m ≤ (a+3)*H
    unfold H at *
    omega

#print axioms priced_transfer
#print axioms reverse_labels
#print axioms simultaneous
end ATL.Encoding.Listed.Wire.Pull.Project

namespace ATL.Encoding.Listed.Forward
open Wire FiniteCGS

/-- Each source contributes a separate hit projecting to z. Each such hit
copies all of z's membership identifiers, at their full output width. -/
private theorem incoming_lower (x : GameInput) (z : State x)
    (incoming : ∀ s : State x, ∃ j, x.game.transition s j = z) :
    x.states.val * (x.players.val * actionProduct (x.game.moveCount z)) *
      indexWidth (x.states.val + x.game.transitionCount) ≤
        (frame.bits (prefixOf (output x))).length := by
  let G := x.game
  let weight := fun u : G.toModel.Copy => (G.memberships (G.toModel.project u)).length
  let hits := fun s : State x => (G.jointProfiles s).map fun j =>
    ATL.Model.Copy.hit (M := G.toModel) s j
  let unit := x.players.val * actionProduct (G.moveCount z)
  have each (s : State x) : unit ≤ ((hits s).map weight).sum := by
    obtain ⟨j,h⟩ := incoming s
    have mem : unit ∈ (hits s).map weight := by
      refine List.mem_map.mpr ⟨.hit s j, List.mem_map.mpr ⟨j,G.mem_jointProfiles s j,rfl⟩,?_⟩
      change (G.memberships (x.game.transition s j)).length = unit
      rw [h, length_memberships]
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    rw [eq,List.sum_append,List.sum_cons]
    omega
  have total (ss : List (State x)) : ss.length * unit ≤ ((ss.flatMap hits).map weight).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,List.map_append,List.sum_append]
      exact Nat.add_le_add (each s) ih
  have mass : x.states.val * unit ≤ G.membershipCount := by
    have h := total (List.finRange x.states.val)
    rw [List.length_finRange] at h
    rw [membershipCount,copies,List.map_append,List.sum_append]
    exact Nat.le_trans h (Nat.le_add_left _ _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ mass)
  change x.game.membershipCount * _ ≤ (Pull.Project.Model.source (output x)).length
  rw [← memberships,← states,Pull.Project.Model.bits,Sets.modelBits,Nat.mul_add]
  omega

private theorem product_one (n : Nat) :
    actionProduct (fun _ : Fin n => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [actionProduct,ih,Nat.one_mul]

private theorem product_at {n : Nat} (i : Fin n) (d : Nat) :
    actionProduct (fun a : Fin n => if a = i then d else 1) = d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ne (a : Fin n) : a.succ ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      simp [actionProduct, ne, product_one]
    · have ne : (0 : Fin (n+1)) ≠ j.succ := by intro h; have := congrArg Fin.val h; simp at this
      simp [actionProduct, ne, ih]

/-- Only player i varies at i. At zero that player chooses any state.
At every other state the two destinations are zero and the state itself. -/
private def sample (n : Nat) (hn : 2 ≤ n) : GameInput where
  players := ⟨n,by omega⟩
  atoms := ⟨1,by decide⟩
  states := ⟨n,by omega⟩
  start := ⟨n-1,show n-1 < n by omega⟩
  rows i := {
    labels := #v[i.val == 0]
    menus := fun a => ⟨if a = i then (if i.val = 0 then n else 2) else 1,
      by split <;> first | omega | split <;> omega⟩
    next := fun j => if i.val == 0 then ⟨(j i).val%n, Nat.mod_lt _ (by omega)⟩
      else if (j i).val == 0 then ⟨0,show 0 < n by omega⟩ else i }
  formula := .atom ⟨0,by decide⟩

private theorem local_count (n : Nat) (hn : 2 ≤ n) (i : Fin n) :
    actionProduct ((sample n hn).game.moveCount i) = if i.val = 0 then n else 2 :=
  product_at i _

private theorem total_count (n : Nat) (hn : 2 ≤ n) :
    (sample n hn).game.transitionCount = 3*n-2 := by
  cases n with
  | zero => omega
  | succ n =>
    change ((List.finRange (n+1)).map fun i =>
      actionProduct ((sample (n+1) hn).game.moveCount i)).sum = _
    erw [List.map_congr_left (l := List.finRange (n+1))
      (g := fun i : Fin (n+1) => if i.val = 0 then n+1 else 2) (fun i _ => local_count _ hn i)]
    have ne (a : Fin n) : a.succ ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simp [ne,List.finRange_succ,Function.comp_def,List.map_const',List.sum_replicate_nat]
    omega

private theorem varies (n : Nat) (hn : 2 ≤ n) : Active.Varies (sample n hn) := by
  intro i
  refine ⟨i,?_⟩
  change 1 < (if i = i then (if i.val = 0 then n else 2) else 1)
  split
  case isFalse h => exact (h rfl).elim
  split <;> omega

private theorem reach (n : Nat) (hn : 2 ≤ n) :
    ∀ s : State (sample n hn), ∃ j, (sample n hn).game.transition s j =
      (⟨0, show 0 < n by omega⟩ : Fin n) := by
  intro s
  refine ⟨fun a => ⟨0,(sample n hn).game.moves_pos s a⟩,?_⟩
  apply Fin.ext
  simp [GameInput.game,sample]

/-- Activity at possibly different states does not control literal frame
length cubically in states plus entries. The bit-priced and compact
results use different quantities and are compatible with this family. -/
private theorem active_frame_obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, let x := Bare.attach g
      let H := g.states.val + x.game.transitionCount
      Active.Varies x ∧ g.atoms.val = 1 ∧ g.players.val = g.states.val ∧
        cutoff ≤ H ∧ C * H^3 < (frame.bits (prefixOf (Bare.expand (Bare.table g)))).length := by
  let b := C*4^3
  let n := 2^b+cutoff+2
  have hn : 2 ≤ n := Nat.le_add_left _ _
  let x := sample n hn
  let H := n+x.game.transitionCount
  let z : Fin n := ⟨0,by omega⟩
  have mass := incoming_lower x z (reach n hn)
  have size : x.game.transitionCount = 3*n-2 := total_count n hn
  have fit : H ≤ 4*n := by unfold H; omega
  have width : b < indexWidth H := by
    have low : 2^b < H := by unfold H n; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_lt_of_le low (indexWidth_fits H))
  refine ⟨Bare.projectGame x,varies n hn,rfl,rfl,?_,?_⟩
  · change cutoff ≤ H
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
  · change C*H^3 < (frame.bits (prefixOf (output x))).length
    have eq : actionProduct (x.game.moveCount z) = n := local_count n hn z
    rw [eq] at mass
    change n*(n*n)*indexWidth H ≤ _ at mass
    apply Nat.lt_of_lt_of_le _ mass
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.pow_le_pow_left fit 3))
    rw [Nat.mul_pow, ← Nat.mul_assoc,Nat.mul_comm (C * _)]
    rw [show n*(n*n) = n^3 by rw [Nat.pow_succ',Nat.pow_two]]
    exact Nat.mul_lt_mul_of_pos_left width (Nat.pow_pos (by omega))
#print axioms active_frame_obstruction
end ATL.Encoding.Listed.Forward
