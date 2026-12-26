import ATL.Complexity.ATSClausePrint
import ATL.Complexity.ATSRecountBinary

/-! MC-011. On a canonically printed instance the arbitrary-name
algorithm emits the precise reductionWord of the numbered proof.
This compares the entire word, not just its truth value. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding

private theorem congruent {m n r s : Nat} (x : Instance m n) (y : Instance r s)
    (a : m = r) (b : n = s) (h : ∀ j k, j.val = k.val → ∀ i,
      (x.clause j i).1.val = (y.clause k i).1.val ∧ (x.clause j i).2 = (y.clause k i).2) :
    (Emit.write x).out = (Emit.write y).out := by
  subst r s
  have t : x.clause = y.clause := by
    funext j i
    exact Prod.ext (Fin.ext (h j j rfl i).1) (h j j rfl i).2
  have e : x = y := by
    cases x; cases y
    cases t
    rfl
  rw [e]

variable {m n : Nat} (x : Instance m n)

theorem read_row (j : Fin (printed x).length) (k : Fin n) (e : j.val = k.val) :
    (printed x).get j = spell x k := by
  change ((List.finRange n).map (spell x))[j.val]'(by simp [e]) = spell x k
  rw [List.getElem_map,List.getElem_finRange]
  congr 1
  apply Fin.ext
  exact e

theorem packed_eq (h : 0 < (printed x).length) :
    (Emit.write (pack (printed x) h).out).out = (Emit.write (compact x)).out := by
  apply congruent
  · rw [names_length,printed_length]
  · exact printed_length x
  · intro j k e i
    rw [pack_get]
    have v := position_val _ (names_positive _ h) _
      (name_mem (printed x) _ (List.get_mem (printed x) j) i)
    simp only [rename,compact]
    rw [v,read_row x j k e]
    rw [printed_names]
    exact ⟨seek_slot x k i,rfl⟩

theorem on_form (f : Form) (p : 0 < f.length) :
    (translate (printForm f)).out = (Emit.write (pack f p).out).out := by
  dsimp only [translate,Emit.extra]
  rw [(parse_iff ..).mpr rfl]
  cases f with
  | nil => contradiction
  | cons => rfl

theorem canonical :
    (translate (write x).out).out = reductionWord x := by
  have p : 0 < (printed x).length := by rw [printed_length]; exact x.positive
  rw [write_eq,on_form _ p,packed_eq,Emit.write_eq]
  rfl

theorem canonical_clock :
    let w := (write x).out
    let t := ATSRecount.translate w
    w.length = n*(6*indexWidth m+7)+1 ∧ t.out = reductionWord x ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ 65565*(n*(6*indexWidth m+7)+5)^3 := by
  have l : (write x).out.length = n*(6*indexWidth m+7)+1 := by
    rw [write_eq,printed_bits]
  have c := ATSRecount.cubic (write x).out
  rw [l] at c
  exact ⟨l,(ATSRecount.translate_out _).trans (canonical x),
    (ATSRecount.translate _).paid,c⟩

end ATL.Complexity.ATSClauses.Binary
