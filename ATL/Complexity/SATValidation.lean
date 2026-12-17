import ATL.Complexity.SATPrefix
import ATL.Complexity.TreeReader

/-! Complete validation of the supplied formula language, including
range checks, missing operands and trailing input. -/
namespace ATL.Complexity.SATValidation
open Encoding Block DecisionLink DecisionSeq SATHeaders SATPrefix

theorem agrees (k p : Positive) (r : Word) :
    (SATInput.parse (prefixBits k p ++ r)).isSome = TreeScan.valid k.val p.val r := by
  apply Bool.eq_iff_iff.mpr
  rw [TreeScan.valid_iff]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    have e := (decodeFormula_iff ..).mpr ((SATInput.parse_iff ..).mp hx).1
    simp only [prefixBits,positive,← putHeader_append,List.nil_append,
      decodeFormula,readFormula,readHeader_putHeader] at e
    cases t : readTree k.val p.val r with
    | none => simp [readHeader_putHeader,t] at e
    | some pair =>
      obtain ⟨f,u⟩ := pair
      cases u with
      | nil => exact ⟨f,(readTree_iff ..).mp t⟩
      | cons => simp [readHeader_putHeader,t] at e
  · rintro ⟨f,rfl⟩
    exact Option.isSome_iff_exists.mpr ⟨_,(SATInput.parse_iff ..).mpr
      ⟨(word k p f).symm,k.property⟩⟩

theorem tree (k p : Positive) (r : Word) :
    let w := prefixBits k p ++ r
    ∃ t ≤ 42*(w.length+5)^5, ∃ l v,
      Call TreeReader.machine (prefixBits k p).length (padded w) t
        (SATInput.parse w).isSome l v ∧
        ((SATInput.parse w).isSome = true → l = w.length ∧ v = padded w) := by
  have eq : TokenCall.headWord k p [] [] = true :: false :: prefixBits k p := by
    simp only [TokenCall.headWord,FieldGap.headers,GameHeaders.bits,List.append_nil]
    rfl
  have z := TreeReader.reads k p [] r
  rw [eq] at z
  obtain ⟨t,le,l,v,⟨q,path,ans⟩,post⟩ := z
  have shifted := TapeShift.translate 2 path
  simp only [TapeShift.shift,List.length_cons,Int.natCast_add,Int.natCast_one] at shifted
  rw [show ((prefixBits k p).length : Int)+1+1-2 = (prefixBits k p).length by omega] at shifted
  dsimp only
  rw [agrees]
  refine ⟨t,?_,l-2,fun j => v (j+2),⟨q,shifted,ans⟩,?_⟩
  · simpa only [List.cons_append,List.length_cons,Nat.add_assoc] using le
  · intro ok
    obtain ⟨hl,hv⟩ := post ok
    subst v
    simp only [List.cons_append,List.length_cons] at hl
    exact ⟨by omega,rfl⟩

abbrev machine := follow (prepare 9) (follow (HeaderSequence.machine 9 2) TreeReader.machine)

def budget (b : Nat) := 4 + (b+1 + 42*(b+5)^5)

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome l v ∧
      ((SATInput.parse w).isSome = true → l = w.length ∧ v = padded w) := by
  cases h : HeaderSequence.read 2 w with
  | none =>
    obtain ⟨t,_,le,bad⟩ := HeaderSequence.failure (window 9 w) h
    rw [reject h]
    exact ⟨4+t,Nat.add_le_add_left (Nat.le_trans le (Nat.le_add_right ..)) 4,
      _,_,pass (write 9 w) (fail _ bad),by simp⟩
  | some r =>
    obtain ⟨k,p,rfl⟩ := (read_iff ..).mp h
    obtain ⟨t,le,l,v,body,ok⟩ := tree k p r
    have front := (advance k p r (window 9 _)).1
    have len : (prefixBits k p).length = k.val+1+(p.val+1) := by
      simp [prefixBits,positive,putHeader_length]
    rw [← len] at front
    exact ⟨_,Nat.add_le_add_left (Nat.add_le_add (by rw [List.length_append]; omega) le) 4,
      l,v,pass (write 9 _) (pass front body),ok⟩

theorem budget_le (b : Nat) : budget b ≤ 43*(b+5)^5 := by
  have h : b+5 ≤ (b+5)^5 := by
    simpa using Nat.pow_le_pow_right (n := b+5) (by omega) (show 1 ≤ 5 by decide)
  unfold budget
  omega

theorem validates :
    machine.DecidesWithin (fun w => (SATInput.parse w).isSome = true)
      (fun b => 43*(b+5)^5) := by
  intro w
  obtain ⟨t,le,_,_,path,_⟩ := run w
  exact ⟨t,Nat.le_trans le (budget_le _),_,(initial path).1,Iff.rfl⟩

/-- Only valid formula instances reach the next machine. The two added
cells remain at negative addresses, and the head is on the first blank. -/
def Solves {n : Nat} (N : Machine n 9) (T : Nat → Nat) : Prop :=
  ∀ x : FormulaInput, 0 < x.players →
    let w := encodeFormula x
    ∃ t ≤ T w.length, ∃ l v, Call N w.length (padded w) t x.sat l v

theorem compose {n : Nat} {N : Machine n 9} {T : Nat → Nat} (h : Solves N T) :
    (follow machine N).DecidesWithin SATInput.language (fun b => budget b + T b) := by
  intro w
  obtain ⟨t,le,l,v,path,post⟩ := run w
  suffices ∃ d ≤ budget w.length + T w.length,
      (follow machine N).FirstHalt w d (suppliedSAT w) by
    obtain ⟨d,bound,halt⟩ := this
    exact ⟨d,bound,_,halt,suppliedSAT_iff w⟩
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    rw [SATInput.rejected e]
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),(initial (fail N path)).1⟩
  | some x =>
    rw [e] at path post
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨rfl,rfl⟩ := post rfl
    obtain ⟨u,hu,_,_,tail⟩ := h x pos
    rw [suppliedSAT,onFormula_encode]
    exact ⟨_,Nat.add_le_add le hu,(initial (pass path tail)).1⟩

theorem transfer {n : Nat} {N : Machine n 9} {d : Nat}
    (h : Solves N (fun b => 2^((b+2)^d))) : InEXPTIME SATInput.language := by
  apply InEXPTIME.of_bound ⟨_,_,_,compose h⟩ 2 (19+d)
  intro b
  have setup : budget b ≤ (b+2)^19 := by
    apply Nat.le_trans (budget_le b)
    have le := Nat.pow_le_pow_left (show b+5 ≤ 3*(b+2) by omega) 5
    rw [Nat.mul_pow] at le
    apply Nat.le_trans (Nat.mul_le_mul_left 43 le)
    rw [← Nat.mul_assoc,show 19 = 14+5 by rfl,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (show 43*3^5 ≤ 2^14 by decide)
      (Nat.pow_le_pow_left (by omega) _))
  let z := (b+2)^(19+d)
  have a : budget b ≤ z := Nat.le_trans setup (Nat.pow_le_pow_right (by omega) (by omega))
  have c : (b+2)^d ≤ z := Nat.pow_le_pow_right (by omega) (by omega)
  have one : 1 ≤ z := Nat.pow_pos (by omega)
  apply Nat.le_trans (Nat.add_le_add (Nat.le_trans a (Nat.le_of_lt Nat.lt_two_pow_self))
    (Nat.pow_le_pow_right (by decide : 0 < 2) c))
  rw [← Nat.mul_two,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (show z+1 ≤ 2*z by omega)

end ATL.Complexity.SATValidation
