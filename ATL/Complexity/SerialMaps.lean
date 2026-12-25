import ATL.Complexity.SerialHardness
import ATL.Complexity.TightPad
import ATL.Complexity.GeneralHard

/-! Word maps from SerialHardness.language for all four signature conventions.
The full equality test rejects well-formed off-fragment inputs as well as
wrong headers and masks. These are size bounds only. The cost of validation
and a polynomial-time output algorithm are separate obligations. -/
namespace ATL.Complexity.SerialMaps
open HardLogic HardFragment FixedMask SerialHardness Encoding

variable {p k : Nat}

/-- A candidate only. Equality of the entire re-encoding guards its use. -/
def candidate : InputFormula k p → F p
  | .atom a => .atom a
  | .neg f => .neg (candidate f)
  | .disj f g | .until _ f g => .disj (candidate f) (candidate g)
  | .next _ f => .next .all (candidate f)
  | .always _ f => .always .all (candidate f)

theorem small (t : InputFormula k p) : Small (candidate t) := by
  induction t <;> simp_all [candidate, Small]

theorem recover (f : F p) (h : Small f) : candidate f.toInput = f := by
  induction f with
  | next q f ih | always q f ih =>
    cases q <;> simp_all [Small, CTL.Formula.toInput, candidate]
  | _ => simp_all [Small, CTL.Formula.toInput, candidate]

abbrev Output := {p : Nat} → F p → Word

def translate (out : Output) (w : Word) : Word :=
  match decodeFormula w with
  | none => []
  | some x =>
    let f := candidate x.tree
    if w = code f then out f else []

theorem canonical_map (out : Output) (f : F p) (h : Small f) :
    translate out (code f) = out f := by
  unfold translate
  rw [show decodeFormula (code f) = some ⟨1,p,f.toInput⟩ from decodeFormula_encode _]
  simp [recover f h]

theorem correct (out : Output) (test : Word → Bool) (bad : test [] = false)
    (ok : ∀ {p} (f : F p), Small f → (test (out f) = true ↔ CTL.FiniteSatisfiable f))
    (w : Word) : test (translate out w) = true ↔ SerialHardness.language w := by
  constructor
  · intro h
    unfold translate at h
    cases e : decodeFormula w with
    | none => simp [e,bad] at h
    | some x =>
      by_cases hw : w = code (candidate x.tree)
      · rw [e] at h
        refine ⟨_,_,small x.tree,hw,(ok _ (small x.tree)).mp ?_⟩
        simpa only [if_pos hw] using h
      · simp [e,hw,bad] at h
  · rintro ⟨p,f,h,rfl,sat⟩
    rw [canonical_map out f h]
    exact (ok f h).mpr sat

def wide (r : Nat) : Output := fun {p} f => encodeFormula ⟨r,p,widen r f⟩
def padded : Output := fun {p} f =>
  encodeFormula ⟨1,p,TightPad.pad f.toInput.decode.baseAtom (widen 1 f)⟩

theorem fixed (hk : 0 < k) (w : Word) :
    fixedSAT k (translate (wide k) w) = true ↔ SerialHardness.language w := by
  apply correct (wide k) (fixedSAT k) (by rfl)
  intro p f h
  simp only [wide,fixedSAT,onFormula_encode,Bool.and_eq_true,decide_eq_true_eq,
    true_and,FormulaInput.sat_iff]
  exact transfer hk f h

theorem supplied (w : Word) :
    suppliedSAT (translate (wide 1) w) = true ↔ SerialHardness.language w := by
  apply correct (wide 1) suppliedSAT (by rfl)
  intro p f h
  rw [wide,suppliedSAT,onFormula_encode,FormulaInput.sat_iff]
  exact transfer (by decide : 0 < 1) f h

theorem tight (w : Word) :
    tightSAT (translate padded w) = true ↔ SerialHardness.language w := by
  apply correct padded tightSAT (by rfl)
  intro p f h
  simp only [padded,tightSAT,onFormula_encode,InputFormula.checkTight_correct,TightPad.tight]
  exact transfer (by decide : 0 < 1) f h

theorem general (w : Word) :
    generalSAT (translate (wide 1) w) = true ↔ SerialHardness.language w := by
  apply correct (wide 1) generalSAT (by rfl)
  intro p f h
  have shift := Formula.general_iff_strict (f := (widen 1 f).decode) (i := id)
    (fun _ _ _ _ h => h) ⟨0,fun x hx => (empty f x hx).elim⟩
  rw [Formula.renamePlayers_id] at shift
  rw [wide,generalSAT,onFormula_encode,InputFormula.checkGeneral_correct]
  exact shift.trans (transfer (by decide : 0 < 1) f h)

/-- Malformed and off-fragment inputs have zero output length. -/
theorem length_of_canonical (out : Output) (b : Nat → Nat)
    (bound : ∀ {p} (f : F p), Small f → (out f).length ≤ b (code f).length)
    (w : Word) : (translate out w).length ≤ b w.length := by
  unfold translate
  cases decodeFormula w with
  | none => exact Nat.zero_le _
  | some x =>
    dsimp only
    split
    · rename_i h
      rw [h]
      exact bound _ (small x.tree)
    · exact Nat.zero_le _

theorem payload (r d : Nat) (f : F p) :
    (widen r f).payloadBits d ≤ (r + 1) * (f.toInput.payloadBits d) := by
  induction f <;>
    simp only [widen, CTL.Formula.toInput, InputFormula.payloadBits, Nat.mul_add,
      Nat.add_mul, Nat.one_mul, Nat.mul_one] at * <;> omega

theorem wide_length (r : Nat) (w : Word) :
    (translate (wide r) w).length ≤ (r + 1) * w.length := by
  apply length_of_canonical (wide r) (fun n => (r + 1) * n)
  intro p f _
  have h := payload r (indexWidth p) f
  simp only [wide,code,encodeFormula_length,Nat.mul_add,Nat.add_mul,Nat.one_mul,
    Nat.mul_one] at *
  omega

theorem atom_width (t : InputFormula k p) (d : Nat) : d ≤ t.payloadBits d := by
  induction t <;> simp only [InputFormula.payloadBits] <;> omega

theorem pad_overhead (f : F p) (h : Small f) :
    (padded f).length = (code f).length + 26 + 2 * indexWidth p := by
  simp only [padded,code,encodeFormula_length,TightPad.pad,TightPad.mark,
    InputFormula.payloadBits,one f h]
  omega

theorem padded_length (w : Word) :
    (translate padded w).length ≤ 3 * w.length + 26 := by
  apply length_of_canonical padded (fun n => 3 * n + 26)
  intro p f h
  rw [pad_overhead f h]
  have low := atom_width f.toInput (indexWidth p)
  simp only [code,encodeFormula_length]
  omega

end ATL.Complexity.SerialMaps
