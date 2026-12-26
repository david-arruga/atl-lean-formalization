import ATL.Complexity.ATSSNSATInputLinear

/-! No SNSAT source word is a proper prefix of another.
Extending or truncating a valid word by even one bit is rejected. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding

private theorem eq_header {a b : Nat} {s t : Word} (h : putHeader a s = putHeader b t) :
    a = b ∧ s = t := by
  have v := congrArg readHeader h
  simpa only [readHeader_putHeader,Option.some.injEq,Prod.mk.injEq] using v

theorem prefix_free {d e : Data} {s : Word} (h : encode d ++ s = encode e) :
    d = e ∧ s = [] := by
  have tail : s = [] := by
    obtain ⟨m,n,p,x,hp⟩ := d
    obtain ⟨m',n',p',x',hp'⟩ := e
    simp only [encode,← putHeader_append,payload] at h
    obtain ⟨rfl,h⟩ := eq_header h
    obtain ⟨rfl,h⟩ := eq_header h
    obtain ⟨rfl,h⟩ := eq_header h
    have q := (matrix m n p).exactRead
    have a := (q _ x.clause s).mpr h.symm
    have b := (q _ x'.clause []).mpr (List.append_nil _).symm
    rw [b] at a
    exact (Prod.mk.inj (Option.some.inj a)).2.symm
  rw [tail,List.append_nil] at h
  exact ⟨injective h,tail⟩

theorem reject_extension (d : Data) {s : Word} (hs : s ≠ []) :
    (parse (encode d ++ s)).out = none := by
  cases h : (parse (encode d ++ s)).out with
  | none => rfl
  | some e => exact False.elim (hs (prefix_free ((parse_iff ..).mp h)).2)

theorem reject_truncation (d : Data) {k : Nat} (hk : k < (encode d).length) :
    (parse ((encode d).take k)).out = none := by
  cases h : (parse ((encode d).take k)).out with
  | none => rfl
  | some e =>
    have full := List.take_append_drop k (encode d)
    rw [(parse_iff ..).mp h] at full
    have n := congrArg List.length (prefix_free full).2
    rw [List.length_drop,List.length_nil] at n
    omega

end ATL.Complexity.ATSSNSAT.Input
