import ATL.Encoding.GuardedSparseSize
import ATL.Encoding.GuardedSparseLiteral

/-! REP-005(2,5). Pay for unsorted lists and then reduce each numbered
menu to the tested values plus at most one other choice. This separates
the dependence on the number of names from the exponential dependence
on guard size. The original source has indexed rows and players. -/
namespace ATL.Encoding.Guarded.Sparse
open Listed Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand

theorem package_linear {k p q : Nat} (r : Named k p q) (w : Nat) (hw : population r ≤ w) :
    (package r).cost ≤ (18*w+33)*Compression.formulaSize r.program := by
  have b (a v) : (substitute r a v).cost ≤ 5*w+6 := by
    have := local_le (fun i => (r.moves i).names.length) a
    unfold population at hw
    exact Nat.le_trans (substitute_cost r a v) (by omega)
  have f := Compression.rewriteProgram_cost (substitute r) r.program _ b
  have g := Nat.mul_le_mul_left (5*w+6+8) (Compression.size_le r.program)
  rw [← Nat.mul_assoc (5*w+6+8) 2,show (5*w+6+8)*2 = 10*w+28 by omega] at g
  have l := lengths_cost r
  have h := players r
  have z : 1 ≤ Compression.formulaSize r.program := Nat.succ_pos _
  have u := Nat.le_mul_of_pos_right w z
  simp only [package,Nat.add_mul,Nat.mul_assoc] at *
  omega

variable (x : Source)

theorem number_linear : (number x).cost ≤ (18*units x+44)*printed x := by
  have t := sum_affine (fun s => (package (x.rows s)).cost)
    (fun s => Compression.formulaSize (x.rows s).program) (18*units x+33) 0 (by
      intro s
      rw [Nat.add_zero]
      apply package_linear
      have h := local_le (fun i => rowSize (x.rows i)) s
      exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans h (Nat.le_add_left ..)))
  have h := x.states.property
  simp only [number,build,batch_cost,printed,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

/-- The extra factor covers access to lists returned by the first
stage. The previous positional charge for the second output still
applies. No menu length occurs inside the exponential. -/
def reducedFront :=
  let b := (number x).out
  (number x).cost + (Compression.budget b + 1) * Compression.front b

def ceiling := (18*units x+44)*printed x +
  2^(5*(x.players.val + x.atoms.val + 2*printed x)+24)

theorem reduced_clock :
    let b := (number x).out
    reducedFront x + Full.duration (Compression.normalize b).out.explicit ≤ ceiling x := by
  intro b
  have d : Compression.budget b ≤ x.players.val + x.atoms.val + 2*printed x :=
    Nat.add_le_add_left (printed_bound x) _
  have e := Input.product (Input.inc (Nat.le_refl (Compression.budget b))) (Compression.literalLinear b)
  rw [Nat.mul_add] at e
  have h := Nat.le_mul_of_pos_left (Full.duration (Compression.normalize b).out.explicit)
    (Nat.succ_pos (Compression.budget b))
  simp only [ceiling,reducedFront,Nat.add_assoc]
  exact Nat.add_le_add (number_linear x) (Nat.le_trans (Nat.add_le_add_left h _)
    (Input.widen e (by omega)))

theorem reduced_explicit :
    let b := (number x).out
    let y := (Compression.normalize b).out
    reducedFront x ≤ ceiling x ∧
    Bare.readGame y.write.out = some (y.explicit,[]) ∧
    (Bare.attach y.explicit).game.transitionCount ≤ 2^(2*printed x) ∧
    (model x.rows).AlternatingBisimulation y.model Eq ∧ y.start = x.start := by
  intro b y
  obtain ⟨_,read,count,rel⟩ := Compression.explicit b
  exact ⟨Nat.le_trans (Nat.le_add_right ..) (reduced_clock x),read,
    Input.widen count (printed_bound x),Compression.through_eq (bisimulation x) rel,rfl⟩

theorem reduced_literal :
    let y := Compression.normalize (number x).out |>.out
    let z := Bare.expand (Bare.table y.explicit)
    let f := prefixOf z
    let a := Full.start y.write.out
    let t := Full.duration y.explicit
    reducedFront x + t ≤ ceiling x ∧
    Full.halt (Full.execute t a) = true ∧
    (∀ n, n < t → Full.halt (Full.execute n a) = false) ∧
    (Full.execute t a).back.work.input = Physical.place (frame.bits f).reverse ∧
    (∀ i : Nat, (Full.execute t a).back.work.input.cells ((i : Int)+1) = (frame.bits f)[i]?) ∧
    (frame.run (frame.bits f)).1 = some (f,[]) ∧
    Sets.Reduced z ∧
    ∃ (ok : z.Valid), ∃ R,
      (model x.rows).AlternatingBisimulation (z.system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start f.start := by
  intro y z f a t
  obtain ⟨_,h,l,b,c,v,r,ok,R,p,u,s,i⟩ := Compression.literal (number x).out
  exact ⟨reduced_clock x,h,l,b,c,v,r,ok,R,Compression.through_eq (bisimulation x) p,u,s,i⟩

end ATL.Encoding.Guarded.Sparse
