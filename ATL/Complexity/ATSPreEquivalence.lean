import ATL.Complexity.ATSPreCertificate

/-! MC-011. The binary promise problem has both a short certificate
and a direct translation back to SAT. These are separate algorithms.
Neither calls an oracle to check the promise. -/
namespace ATL.Complexity.ATSPreWord
open Encoding Listed Listed.Certificate ATSOnWords ATSClauses

theorem certificate_iff {w : Word} (promise : Promised w) :
    Pre w ↔ ∃ z : Word, z.length ≤ w.length ∧ (certificate w z).out = true := by
  obtain ⟨x,e,ok,c,a,h⟩ := promise
  have r := (Listed.Wire.decode_iff ..).mp e
  have u := binary x ok x.start (fun i => c[i.val]) (fun i => (x.rows i).labels[a.val])
  have t := ATSQuery.row_budget x x.start
  rw [← r] at t
  simp only [certificate,ATSDecode.parse_out,e,test,h]
  constructor
  · rintro ⟨s,j,_,v,b,g,l⟩
    rw [e] at j
    cases j
    rw [h] at g
    cases g
    obtain ⟨z,m,d⟩ := u.mp l
    exact ⟨z,by omega,d⟩
  · rintro ⟨z,_,d⟩
    have q := short _ _ _ _ d
    have l := Nat.le_trans q ((x.rows x.start).choices_le (ok x.start))
    exact ⟨x,e,ok,c,a,h,u.mpr ⟨z,l,d⟩⟩

theorem quadratic {w : Word} (promise : Promised w) :
    Pre w ↔ ∃ z : Word, z.length ≤ w.length ∧ (certificate w z).out = true ∧
      (certificate w z).cost ≤ 116*(w.length+1)^2 := by
  rw [certificate_iff promise]
  constructor
  · rintro ⟨z,l,h⟩
    have := certificate_cost w z
    have v : w.length+1 ≤ (w.length+1)^2 := Nat.le_self_pow (by decide) _
    exact ⟨z,l,h,by omega⟩
  · rintro ⟨z,l,h,_⟩
    exact ⟨z,l,h⟩

theorem exchange (w : Word) (p : Promised w) :
    let t := translate w
    (Binary.Yes t.out ↔ Pre w) ∧ t.out.length ≤ t.cost ∧ t.cost ≤ 420*(w.length+1)^2 ∧
    Promised (Binary.translate t.out).out ∧ (Pre (Binary.translate t.out).out ↔ Pre w) :=
  ⟨correct p,(translate w).paid,cost w,(Binary.reduction _).1,(Binary.pre _).trans (correct p)⟩

end ATL.Complexity.ATSPreWord
