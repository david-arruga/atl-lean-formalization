import ATL.Encoding.GuardedIndex
import ATL.Encoding.GuardedSharp

/-! REP-005(2,5). Charge a constant for each query to a supplied
direct-address table. The indexed pass returns the very same lists
as the sequential pass. Thus the remainder of either translation
is literally unchanged, including the final physical machine. -/
namespace ATL.Encoding.Guarded.Sparse.Index
open Listed Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand

abbrev Supply (x : Source) := ∀ s a, Index ((x.rows s).moves a)
variable {x : Source} (idx : Supply x)

def build := batch fun s => package (idx s)

theorem identical : (build idx).out = (Sparse.build x).out := by
  simp only [build,Sparse.build,batch_out,same_package]

def number : Bill Input :=
  let t := build idx
  ⟨⟨x.players,x.atoms,x.states,x.start,
    FromATS.readRows t.out (by rw [identical]; exact build_length x)⟩,t.cost + 5⟩

theorem same_rows : (number idx).out.rows = (Sparse.number x).out.rows := by
  let T := {xs : List (FromATS.Entry x.players.val x.atoms.val x.states.val) //
    xs.length = x.states.val}
  let l : T := ⟨(build idx).out,by rw [identical]; exact build_length x⟩
  let r : T := ⟨(Sparse.build x).out,build_length x⟩
  have e : l = r := Subtype.ext (identical idx)
  exact congrArg (fun v : T => FromATS.readRows v.val v.property) e

theorem eq : (number idx).out = (Sparse.number x).out :=
  congrArg (Input.mk x.players x.atoms x.states x.start) (same_rows idx)

theorem relation : (model x.rows).AlternatingBisimulation (number idx).out.model Eq := by
  let w (rs : Fin x.states.val → Row x.players.val x.atoms.val x.states.val) :=
    (model x.rows).AlternatingBisimulation
      (game x.players.property (fun s => (rs s).expand)).toModel Eq
  exact Eq.mpr (congrArg w (same_rows idx)) (bisimulation x)

theorem cost :
    (number idx).cost ≤ (6*x.players.val+9)*x.states.val + 30*(printed x - x.states.val)+7 := by
  have v := sum_affine (fun s => (package (idx s)).cost)
    (fun s => Compression.formulaSize (x.rows s).program) 30 (6*x.players.val+5)
    (fun s => by rw [Nat.add_comm]; exact charge _)
  simp only [number,build,batch_cost,printed,Nat.add_sub_cancel_left,Nat.add_mul] at v ⊢
  omega

def budget (x : Source) := x.players.val+x.atoms.val+2*printed x

theorem overhead : (number idx).cost ≤ 2^(2*budget x+6) := by
  have q : x.states.val ≤ printed x := Nat.le_add_right ..
  have e : x.players.val + printed x ≤ budget x := by unfold budget; omega
  have a := Nat.mul_le_mul (show 6*x.players.val+9 ≤ 9*(budget x+1) by omega)
    (show x.states.val ≤ budget x+1 by omega)
  have f := Nat.mul_le_mul_left 30 (show printed x-x.states.val ≤ (budget x+1)^2 from
    Nat.le_trans (by omega) (Compression.square _))
  have g : 1 ≤ (budget x+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.mul_assoc,← Nat.pow_two] at a
  have t := cost idx
  have z : (number idx).cost ≤ 64*(budget x+1)^2 := by omega
  have p := Nat.pow_le_pow_left (Input.inc (Nat.le_refl (budget x))) 2
  rw [← Nat.pow_mul] at p
  exact Nat.le_trans z (Input.widen (Input.product (by decide : 64 ≤ 2^6) p) (by omega))

def front :=
  let b := (number idx).out
  (number idx).cost + (Compression.budget b + 1) * Compression.front b

theorem clock :
    let b := (number idx).out
    front idx + Full.duration (Compression.normalize b).out.explicit ≤ 2^(5*budget x+25) := by
  intro b
  have d : Compression.budget b ≤ budget x := by
    unfold b
    rw [eq]
    exact Nat.add_le_add_left (printed_bound x) _
  have e := Input.product (Input.inc (Nat.le_refl (Compression.budget b))) (Compression.literalLinear b)
  rw [Nat.mul_add] at e
  have h := Nat.le_mul_of_pos_left (Full.duration (Compression.normalize b).out.explicit)
    (Nat.succ_pos (Compression.budget b))
  simp only [front,Nat.add_assoc]
  exact Input.combine (Input.widen (overhead idx) (by omega))
    (Nat.le_trans (Nat.add_le_add_left h _) (Input.widen e (by omega)))

theorem explicit :
    let b := (number idx).out
    let y := (Compression.normalize b).out
    front idx ≤ 2^(5*budget x+25) ∧
    Bare.readGame y.write.out = some (y.explicit,[]) ∧
    (Bare.attach y.explicit).game.transitionCount ≤ profileCap x ∧
    (model x.rows).AlternatingBisimulation y.model Eq ∧ y.start = x.start := by
  intro b y
  have m : (Bare.attach y.explicit).game.transitionCount ≤ profileCap x := by
    unfold y b
    rw [eq]
    exact (tableSharp x).1
  exact ⟨Nat.le_trans (Nat.le_add_right ..) (clock idx),y.read_back,m,
    Compression.through_eq (relation idx) (Compression.same_states b),rfl⟩

theorem literal :
    let y := Compression.normalize (number idx).out |>.out
    let z := Bare.expand (Bare.table y.explicit)
    let f := prefixOf z
    let a := Full.start y.write.out
    let t := Full.duration y.explicit
    front idx + t ≤ 2^(5*budget x+25) ∧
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
  obtain ⟨_,h,l,b,c,v,r,ok,R,p,u,s,i⟩ := Compression.literal (number idx).out
  exact ⟨clock idx,h,l,b,c,v,r,ok,R,Compression.through_eq (relation idx) p,u,s,i⟩

end ATL.Encoding.Guarded.Sparse.Index
