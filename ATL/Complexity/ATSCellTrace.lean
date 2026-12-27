import ATL.Complexity.ATSCellVerifier

/-! Any consistent transcript satisfies the local equations.
Only already answered addresses may be read from its masked prefix. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSPromise ATSSequential
variable {V : Language} {w : Word} {s : Source}

theorem spare (w : Word) : 1 < span w := by
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2^4)
    (Nat.pow_le_pow_left (show 2 ≤ base w by unfold base; omega) 4)

namespace Rule
variable (R : Rule)

def Stable (w : Word) (h : Word) :=
  ∀ r : Nat, r < span w → ∃ u : Word, (∀ i, i < r → bit u i = bit h i) ∧
    (bit h r = true ↔ ∃ z : Word, z.length = base w ∧ task R w u z r)

theorem stable (v : Implements R V) {a : Fin (span w) → Bool}
    (d : ATSSequential.Consistent V w (base w) a) : Stable R w (List.ofFn a) := by
  intro r l
  let j : Fin (span w) := ⟨r,l⟩
  refine ⟨List.ofFn (earlier a j),?_,?_⟩
  · intro i e
    have t : i < span w := by omega
    simp [bit,earlier,j,t,e]
  · have g : bit (List.ofFn a) r = a j := by simp [bit,l,j]
    rw [g,d j]
    exact exists_congr fun z => and_congr_right (fun _ => v w a j z)

theorem initial {h : Word} (a : Stable R w h) :
    bit h 0 = true ↔ ¬ ATSSNSAT.Input.Legal w := by
  obtain ⟨u,_,e⟩ := a 0 (Nat.zero_lt_of_lt (spare _))
  simpa only [e,task,true_and,not_true_eq_false,false_and,or_false] using invalid w

theorem enabled {h : Word} (a : Stable R (wire s) h) (ok : s.Valid) :
    ¬ bit h 0 = true := by
  rw [initial R a]
  exact fun g => g ⟨s,(Wire.decode_iff ..).mpr rfl,ok⟩

theorem question {h : Word} (a : Stable R (wire s) h) (ok : s.Valid)
    {r : Nat} (l : 0 < r) (g : r < span (wire s)) :
    ∃ u, (∀ i, i < r → bit u i = bit h i) ∧
      (bit h r = true ↔ ∃ z : Word, z.length = base (wire s) ∧ body R s u z r) := by
  obtain ⟨u,b,e⟩ := a r g
  have t : ¬bit u 0 = true := by rw [b 0 l]; exact enabled R a ok
  have d : Wire.decode (wire s) = some s := (Wire.decode_iff ..).mpr rfl
  refine ⟨u,b,?_⟩
  rw [e]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  simp only [task,Nat.ne_of_gt l,false_and,false_or,t,Bool.false_eq_true,not_false_eq_true,true_and,d,
    Option.some.injEq]
  exact ⟨by rintro ⟨j,rfl,h⟩; exact h,fun h => ⟨s,rfl,h⟩⟩

theorem last {h : Word} (a : Stable R (wire s) h) (ok : s.Valid) :
    bit h (span (wire s)-1) = true ↔ root s h := by
  have t := spare (wire s)
  obtain ⟨u,b,e⟩ := question R a ok (r:=span (wire s)-1) (by omega) (by omega)
  have g : s.start.val < rad s := Nat.lt_trans s.start.isLt (width_lt s)
  have r : root s u ↔ root s h := by
    unfold root rad
    rw [b _ (space (w:=wire s) (size_lt s) (width_lt s) g)]
  rw [e]
  simp only [body,true_and,not_true_eq_false,false_and,or_false,r]
  exact ⟨fun ⟨_,_,v⟩ => v,fun v => ⟨List.replicate _ false,List.length_replicate,v⟩⟩

theorem rejected {h : Word} (a : Stable R w h) (g : ¬ATSSNSAT.Input.Legal w) :
    ¬ bit h (span w-1) = true := by
  have t := spare w
  obtain ⟨u,b,e⟩ := a (span w-1) (by omega)
  have d := (initial R a).mpr g
  rw [e]
  rintro ⟨z,_,⟨j,_⟩|⟨_,v,_⟩⟩
  · omega
  · exact v ((b 0 (by omega)).trans d)

end Rule

def Stable := Rule.Stable standard

theorem stable (v : Implements V) {a : Fin (span w) → Bool}
    (d : ATSSequential.Consistent V w (base w) a) : Stable w (List.ofFn a) :=
  Rule.stable standard v d

theorem initial {h : Word} (a : Stable w h) :
    bit h 0 = true ↔ ¬ ATSSNSAT.Input.Legal w :=
  Rule.initial standard a

theorem enabled {h : Word} (a : Stable (wire s) h) (ok : s.Valid) :
    ¬ bit h 0 = true :=
  Rule.enabled standard a ok

theorem question {h : Word} (a : Stable (wire s) h) (ok : s.Valid)
    {r : Nat} (l : 0 < r) (g : r < span (wire s)) :
    ∃ u, (∀ i, i < r → bit u i = bit h i) ∧
      (bit h r = true ↔ ∃ z : Word, z.length = base (wire s) ∧ body s u z r) :=
  Rule.question standard a ok l g

theorem last {h : Word} (a : Stable (wire s) h) (ok : s.Valid) :
    bit h (span (wire s)-1) = true ↔ root s h :=
  Rule.last standard a ok

theorem rejected {h : Word} (a : Stable w h) (g : ¬ATSSNSAT.Input.Legal w) :
    ¬ bit h (span w-1) = true :=
  Rule.rejected standard a g

end ATL.Complexity.ATSCell
