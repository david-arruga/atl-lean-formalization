import ATL.Encoding.GuardedShrink
import ATL.Encoding.GuardedRewrite
import ATL.Encoding.GuardedToATS

/-! Materialize a new ordered program and a new menu vector before
expansion. No input menu is scanned up to its original cardinality. -/
namespace ATL.Encoding.Guarded.Compression
variable {k p q : Nat} (r : Row k p q)

def package : Bill (FromATS.Entry k p q) :=
  let cs := lengths r
  let t := rewriteProgram (replace r) r.program
  ⟨⟨r.labels,cs.out,by rw [show cs = lengths r from rfl,lengths_out,List.length_map,
    List.length_finRange],t.out⟩,cs.cost + t.cost + 3⟩

theorem package_read : (package r).out.read =
    ⟨r.labels,dims r,(rewriteProgram (replace r) r.program).out⟩ := by
  have e : (package r).out.read.menus = dims r := by
    funext a
    have h := batch_get (cardinality r) a
    rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact a.isLt), cardinality_out] at h
    exact Option.some.inj h
  exact congrArg (fun m => Row.mk r.labels m (rewriteProgram (replace r) r.program).out) e

theorem package_expand : (package r).out.read.expand = reduced r := by
  rw [package_read]
  exact congrArg (GameRow.mk r.labels (dims r)) (funext fun j =>
    rewriteProgram_eval (replace r) r.program (values j) (values (expand r j)) (replace_eval r j))

theorem package_size : ToExplicit.mass (package r).out.read ≤ (package r).cost := by
  rw [package_read]
  have := (lengths_bound r).1
  have := rewriteProgram_size (replace r) r.program (replace_size r)
  simp only [ToExplicit.mass,package]
  omega

theorem package_cost (b : Nat) (h : formulaSize r.program ≤ b) (hk : k ≤ b) :
    (package r).cost ≤ 400*(b+1)^3 := by
  have t := (lengths_bound r).2
  have g := rewriteProgram_cost (replace r) r.program _ (replace_cost r)
  have h2 : (formulaSize r.program+1)^2 ≤ (b+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
  have h3 : b+1 ≤ (b+1)^3 := Nat.le_trans (square b)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have s := square b
  have v := Nat.mul_le_mul (show 68*(formulaSize r.program+1)^2 ≤ 68*(b+1)^2 by omega)
    (show k ≤ b+1 by omega)
  have u := Nat.mul_le_mul (show 88*(formulaSize r.program+1)^2+8 ≤ 96*(b+1)^2 by omega)
    (show r.program.size ≤ 2*(b+1) by have := size_le r.program; omega)
  rw [Nat.mul_assoc 68 ((b+1)^2),← Nat.pow_succ,show Nat.succ 2 = 3 from rfl] at v
  rw [Nat.mul_mul_mul_comm,← Nat.pow_succ,show Nat.succ 2 = 3 from rfl] at u
  simp only [package]
  omega

variable (x : Input)
def budget := x.players.val + x.atoms.val + Boundary.implicitSize x
def build := batch fun s => package (x.rows s)

theorem build_length : (build x).out.length = x.states.val := by
  rw [build,batch_out,List.length_map,List.length_finRange]

def normalize : Bill Input :=
  let t := build x
  ⟨⟨x.players,x.atoms,x.states,x.start,FromATS.readRows t.out (build_length x)⟩,t.cost + 5⟩

theorem at_state (s : Fin x.states.val) :
    (normalize x).out.rows s = (package (x.rows s)).out.read := by
  have h := batch_get (fun i => package (x.rows i)) s
  rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact s.isLt)] at h
  exact congrArg FromATS.Entry.read (Option.some.inj h)

theorem output : (normalize x).out.explicit = compact x :=
  congrArg (Listed.Forward.Bare.Game.mk x.players x.atoms x.states x.start)
    (funext fun s => (congrArg Row.expand (at_state x s)).trans (package_expand _))

theorem same_states : x.model.AlternatingBisimulation (normalize x).out.model Eq := by
  change x.model.AlternatingBisimulation
    (game x.players.property (fun s => ((normalize x).out.rows s).expand)).toModel Eq
  have e : (fun s : Fin x.states.val => ((normalize x).out.rows s).expand) =
      fun s => reduced (x.rows s) :=
    funext fun s => (congrArg Row.expand (at_state x s)).trans (package_expand _)
  exact Eq.mpr (congrArg (fun rs : Fin x.states.val → GameRow x.players.val x.atoms.val x.states.val =>
    x.model.AlternatingBisimulation (game x.players.property rs).toModel Eq) e) (identical_states x)

theorem charges :
    (normalize x).out.units ≤ x.players.val + x.atoms.val + (normalize x).cost := by
  have u := GameBounds.sum_mono (List.finRange x.states.val)
    (fun s => ToExplicit.mass ((normalize x).out.rows s))
    (fun s => (package (x.rows s)).cost) (by
      intro s
      rw [at_state]
      exact package_size _)
  change x.players.val + x.atoms.val + x.states.val +
    sum (fun s : Fin x.states.val => ToExplicit.mass ((normalize x).out.rows s)) ≤
    x.players.val + x.atoms.val + ((build x).cost + 5)
  rw [build,batch_cost]
  unfold sum
  omega

theorem normalize_cost :
    x.players.val + x.atoms.val + (normalize x).cost ≤ 420*(budget x+1)^4 := by
  have t : x.players.val+x.atoms.val+x.states.val ≤ budget x := by
    unfold budget Boundary.implicitSize
    omega
  have h (s : Fin x.states.val) :
      (package (x.rows s)).cost ≤ 400*(budget x+1)^3 := by
    apply package_cost
    · have := local_le (fun i => formulaSize (x.rows i).program) s
      unfold budget Boundary.implicitSize
      omega
    · omega
  have e := sum_constant _ _ h
  have v := Nat.mul_le_mul_left (400*(budget x+1)^3) (show x.states.val ≤ budget x+1 by omega)
  rw [Nat.mul_assoc 400 _ (budget x+1),← Nat.pow_succ,show Nat.succ 3 = 4 from rfl] at v
  have z : budget x+1 ≤ (budget x+1)^4 := Nat.le_trans (square _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  simp only [normalize,build,batch_cost]
  omega

end ATL.Encoding.Guarded.Compression
