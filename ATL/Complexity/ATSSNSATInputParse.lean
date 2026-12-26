import ATL.Complexity.ATSSNSATInputMatrix
import ATL.Complexity.ATSSNSATCorrect

/-! Three consecutive unary headers give the local variable count,
clauses per level and number of levels. The last two must be positive.
The payload is the ordered matrix of tagged signed literals. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding Guarded

def encode (d : Data) :=
  putHeader d.m (putHeader d.n (putHeader d.p (payload d)))

/-- The suffix length is a conservative budget on the unary scan.
It is accounting data. The computation with its counter erased
performs only readHeader and follows the successful branch. -/
def header (k : Nat → Word → Bill (Option Data)) (w : Word) : Bill (Option Data) :=
  match readHeader w with
  | none => ⟨none,8*w.length+8⟩
  | some (b,r) =>
    let t := k b r
    ⟨t.out,t.cost+(8*w.length+8)⟩

theorem header_read (k : Nat → Word → Bill (Option Data)) (b : Nat) (r : Word) :
    (header k (putHeader b r)).out = (k b r).out := by
  simp only [header,readHeader_putHeader]

theorem header_sound {k : Nat → Word → Bill (Option Data)} {w : Word} {d : Data}
    (h : (header k w).out = some d) :
    ∃ b r, w = putHeader b r ∧ (k b r).out = some d := by
  simp only [header] at h
  split at h
  · contradiction
  · rename_i b r e
    exact ⟨b,r,(readHeader_iff ..).mp e,h⟩

def parse := header fun m => header fun n => header (complete m n)

theorem parse_iff (w : Word) (d : Data) : (parse w).out = some d ↔ w = encode d := by
  constructor
  · intro h
    obtain ⟨m,r,rfl,h1⟩ := header_sound h
    obtain ⟨n,s,rfl,h2⟩ := header_sound h1
    obtain ⟨p,t,rfl,h3⟩ := header_sound h2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := complete_sound h3
    rfl
  · rintro rfl
    simp only [parse,encode,header_read,complete_read]

theorem round_trip (d : Data) : (parse (encode d)).out = some d :=
  (parse_iff ..).mpr rfl

theorem injective {d e : Data} (h : encode d = encode e) : d = e := by
  have v := round_trip d
  rw [h,round_trip] at v
  exact Option.some.inj v.symm

theorem dimensions {w : Word} {d : Data} (h : (parse w).out = some d) :
    d.m ≤ w.length ∧ d.n ≤ w.length ∧ d.p ≤ w.length := by
  rw [(parse_iff ..).mp h]
  simp only [encode,putHeader_length]
  omega

def Yes (w : Word) := ∃ d, w = encode d ∧ ATSSNSAT.Yes d.game d.positive

theorem yes_iff (w : Word) :
    Yes w ↔ ∃ d, (parse w).out = some d ∧ ATSSNSAT.Yes d.game d.positive := by
  simp only [Yes,parse_iff]

theorem yes_encode (d : Data) : Yes (encode d) ↔ ATSSNSAT.Yes d.game d.positive := by
  rw [yes_iff,round_trip]
  simp

end ATL.Complexity.ATSSNSAT.Input
