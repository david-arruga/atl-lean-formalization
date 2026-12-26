import ATL.Encoding.GuardedSparseGame
import ATL.Encoding.GuardedLiteral

/-! REP-005(5) with explicitly supplied natural action names.
The physical back end expands references to all locations. The
first stage counts indexed operations, including name lookup and
the emission of the intermediate query-free explicit word. -/
namespace ATL.Encoding.Guarded.Sparse
open Listed Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand
variable (x : Source)

theorem literal_time : front x + Full.duration (number x).out.explicit ≤ 2^(36*units x+15) := by
  have t := dense_size x
  exact Input.combine (Input.widen (front_clock x) (by omega))
    (Input.widen (Compression.literalDuration _) (by omega))

theorem literal :
    let y := (number x).out
    let z := Bare.expand (Bare.table y.explicit)
    let f := prefixOf z
    let a := Full.start y.write.out
    let t := Full.duration y.explicit
    front x + t ≤ 2^(36*units x+15) ∧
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
  obtain ⟨_,h,l,b,c,v,r,ok,R,p,u,s,i⟩ := Compression.literalDirect y
  exact ⟨literal_time x,h,l,b,c,v,r,ok,R,Compression.through_eq (bisimulation x) p,u,s,i⟩

end ATL.Encoding.Guarded.Sparse
