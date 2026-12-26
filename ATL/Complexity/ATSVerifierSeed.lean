import ATL.Complexity.ClaimIndex
import ATL.Encoding.Fields

/-! MC-011. The verifier input is a self-delimiting source word
followed by p freely chosen witness bits. Extra circular cells are
blank. Only addresses in the witness interval use the selected bit. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding
variable {n a H p : Nat} (M : Machine n a)

def prefixOf (w : Word) : Word := putHeader w.length w

theorem prefix_length (w : Word) : (prefixOf w).length = 2*w.length+1 := by
  rw [prefixOf,putHeader_length]
  omega

theorem prefix_pair (w z : Word) : prefixOf w ++ z = putHeader w.length (w ++ z) :=
  (putHeader_append w.length w z).symm

/-- Slot p can be sampled outside the witness interval. Its value
does not affect the initial symbol. -/
def slot (p : Nat) (u : Word) (i : Index H) : Fin (p+1) :=
  ⟨min p (i.val-u.length), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

def seed (p : Nat) (u : Word) (i : Index H) (b : Bool) : Cell n a :=
  ⟨if h : i.val < u.length then .input u[i.val]
   else if i.val < u.length + p then .input b else .blank,
   if i.val = 0 then some M.start else none⟩

def unpack (p : Nat) (g : Fin (p+1) → Bool) : Word :=
  List.ofFn fun i : Fin p => g i.castSucc

theorem unpack_length (g : Fin (p+1) → Bool) : (unpack p g).length = p := by
  simp [unpack]

def fill (p : Nat) (z : Word) (i : Fin (p+1)) : Bool := z[i.val]?.getD false

theorem unpack_fill (z : Word) (hz : z.length = p) : unpack p (fill p z) = z := by
  apply List.ext_getElem
  · rw [unpack_length,hz]
  · intro j h hj
    simp [unpack,fill,List.getElem?_eq_getElem hj]

theorem seed_eq (u : Word) (g : Fin (p+1) → Bool) (i : Index H) :
    seed M p u i (g (slot p u i)) = M.circularRun H (u ++ unpack p g) 0 i := by
  change _ = (M.initial (u ++ unpack p g)).row i.val
  simp only [seed,Config.row,Machine.initial,Cell.mk.injEq,Int.natCast_eq_zero,
    and_true]
  by_cases hu : i.val < u.length
  · rw [dif_pos hu, Machine.initialTape_get _ _ (by simp; omega),List.getElem_append_left hu]
  rw [dif_neg hu]
  by_cases hz : i.val < u.length + p
  · rw [if_pos hz,Machine.initialTape_get _ _ (by rw [List.length_append,unpack_length]; omega),
      List.getElem_append_right (Nat.le_of_not_gt hu)]
    simp only [unpack,List.getElem_ofFn,slot,Nat.min_eq_right (by omega : i.val-u.length ≤ p)]
    rfl
  · rw [if_neg hz,Machine.initialTape_blank]
    right
    rw [List.length_append,unpack_length]
    omega

/-- Every marked cell must be an accepting head. -/
def good (x : Cell n a) : Bool :=
  match x.control with
  | none => true
  | some q => M.answer q == some true

theorem good_iff (w : Word) (h : w.length ≤ H) :
    (∀ i, good M (M.circularRun H w H i) = true) ↔ M.observe w H = some true := by
  constructor
  · intro f
    specialize f (addr H (M.run w H).head)
    simp [good,M.circularRun_control h (Nat.le_refl H)] at f
    exact f
  · intro e i
    unfold Machine.observe at e
    unfold good
    rw [M.circularRun_control h (Nat.le_refl H)]
    by_cases t : i = addr H (M.run w H).head <;> simp [t,e]

end ATL.Complexity.ATSVerifier
