import ATL.Complexity.ATSVerifierCorrect
import ATL.Complexity.Decision

/-! A deterministic verifier with two history blocks followed by
a free certificate. Pinning the first two blocks in the tableau
leaves exactly the certificate bits existentially quantified. -/
namespace ATL.Complexity.ATSVerifier.History
open Encoding ATSClauses
variable {n a p k : Nat}

def address (k : Nat) (b : Bool) (t : Fin p) : Fin (p+p+k+1) :=
  ⟨if b then p+t.val else t.val,by split <;> omega⟩

/-- The presence mask precedes the answer mask. Both are in
increasing order and precede the unrestricted certificate. -/
def slot (n a H p k : Nat) (b : Bool) (t : Fin p) : Fin (count n a H (p+p+k)) :=
  witness n a H (address k b t)

def input (w : Word) (present prior : Fin p → Bool) (z : Word) : Word :=
  prefixOf w ++ (List.ofFn present ++ List.ofFn prior ++ z)

theorem input_length (w : Word) (present prior : Fin p → Bool) (z : Word) :
    (input w present prior z).length = 2*w.length+1+(p+p+z.length) := by
  simp only [input,List.length_append,prefix_length,List.length_ofFn]

def tail (p k : Nat) (g : Fin (p+p+k+1) → Bool) : Word :=
  List.ofFn fun i : Fin k => g ⟨p+p+i.val,by omega⟩

theorem tail_length (g : Fin (p+p+k+1) → Bool) : (tail p k g).length = k := by
  simp [tail]

theorem split (g : Fin (p+p+k+1) → Bool) (present prior : Fin p → Bool)
    (h : ∀ t : Fin p, g (address k false t) = present t ∧
      g (address k true t) = prior t) :
    unpack (p+p+k) g = List.ofFn present ++ List.ofFn prior ++ tail p k g := by
  rw [unpack,List.ofFn_add,List.ofFn_add]
  have e : (fun t => g (address k false t)) = present := funext (fun t => (h t).1)
  have f : (fun t => g (address k true t)) = prior := funext (fun t => (h t).2)
  rw [← e,← f]
  rfl

theorem pinned (present prior : Fin p → Bool) (z : Word) (t : Fin p) :
    let g := fill (p+p+k) (List.ofFn present ++ List.ofFn prior ++ z)
    g (address k false t) = present t ∧ g (address k true t) = prior t := by
  have h : t.val < (List.ofFn present).length := by simp
  have l : t.val < (List.ofFn prior).length := by simp
  change ((List.ofFn present ++ List.ofFn prior ++ z)[t.val]?).getD false = _ ∧
    ((List.ofFn present ++ List.ofFn prior ++ z)[p+t.val]?).getD false = _
  rw [List.append_assoc,List.getElem?_append_left h,
    List.getElem?_append_right (by simp : (List.ofFn present).length ≤ p+t.val),
    List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_append_left l]
  simp

variable (M : Machine n a) (H p k : Nat) (w : Word) (present prior : Fin p → Bool)

/-- Project out precisely the final k bits. No condition is imposed
on the masks, including at a position marked absent. -/
theorem projection (fit : 2*w.length+1+(p+p+k) ≤ H) :
    (∃ v, CNF.Holds (formula M H (p+p+k) w) v ∧
      ∀ t : Fin p, v (slot n a H p k false t) = present t ∧
        v (slot n a H p k true t) = prior t) ↔
    ∃ z : Word, z.length = k ∧ M.observe (input w present prior z) H = some true := by
  have h : (prefixOf w).length + (p+p+k) ≤ H := by rwa [prefix_length]
  constructor
  · rintro ⟨v,hv,fixed⟩
    have e := sound M (prefixOf w) v h hv
    rw [split (read v) present prior fixed] at e
    exact ⟨_,tail_length _,e⟩
  · rintro ⟨z,l,e⟩
    let bits := List.ofFn present ++ List.ofFn prior ++ z
    have bl : bits.length = p+p+k := by simp only [bits,List.length_append,List.length_ofFn,l]
    let g := fill (p+p+k) bits
    refine ⟨actual M H (prefixOf w) g,complete M _ _ h ?_,?_⟩
    · rwa [show unpack (p+p+k) g = bits from unpack_fill bits bl]
    · change ∀ t : Fin p,
        read (actual M H (prefixOf w) g) (address k false t) = present t ∧
        read (actual M H (prefixOf w) g) (address k true t) = prior t
      rw [read_actual]
      exact pinned present prior z

theorem transfer (fit : 2*w.length+1+(p+p+k) ≤ H) {V : Language} {d : Nat}
    (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (clock : (2*w.length+1+(p+p+k)+2)^d ≤ H) :
    (∃ v, CNF.Holds (formula M H (p+p+k) w) v ∧
      ∀ t : Fin p, v (slot n a H p k false t) = present t ∧
        v (slot n a H p k true t) = prior t) ↔
    ∃ z : Word, z.length = k ∧ V (input w present prior z) := by
  have ok (z : Word) (l : z.length = k) :
      M.observe (input w present prior z) H = some true ↔ V (input w present prior z) := by
    apply dec.accepts
    rwa [input_length,l]
  rw [projection M H p k w present prior fit]
  exact ⟨fun ⟨z,l,e⟩ => ⟨z,l,(ok z l).mp e⟩,fun ⟨z,l,e⟩ => ⟨z,l,(ok z l).mpr e⟩⟩

end ATL.Complexity.ATSVerifier.History
