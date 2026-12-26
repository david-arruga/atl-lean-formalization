import ATL.Encoding.Fields
import ATL.Completeness.MoveTable
import ATL.Model.FiniteCGS

/-! Raw input to the predecessor circuit for a single location.
There are k coalition bits, q target bits and one destination field
for each of the p^k profiles. The parameters are external. Bits at
and beyond the prescribed length are irrelevant to representation. -/
namespace ATL.CPreCircuit
open Encoding
variable {k q p : Nat}

def rawLength (k q p : Nat) := k + q + p^k * indexWidth q

def destination (k q : Nat) (i j : Nat) := k + q + i * indexWidth q + j

def digit (a : Fin q) (j : Fin (indexWidth q)) : Bool :=
  (putIndex a [])[j.val]'(by simp [putIndex_length])

theorem digit_injective {a b : Fin q} (h : ∀ j, digit a j = digit b j) : a = b := by
  have e : putIndex a [] = putIndex b [] := by
    apply List.ext_getElem (by simp [putIndex_length])
    intro j hj _
    exact h ⟨j,by simpa [putIndex_length] using hj⟩
  have v := readIndex_putIndex a []
  rw [e,readIndex_putIndex] at v
  exact (Prod.mk.inj (Option.some.inj v)).1.symm

theorem rawLength_bounds (k q p : Nat) (hp : 0 < p) :
    k ≤ rawLength k q p ∧ q ≤ rawLength k q p ∧
    p^k ≤ rawLength k q p ∧ indexWidth q ≤ rawLength k q p := by
  have := Nat.le_mul_of_pos_right (p^k) (indexWidth_pos q)
  have := Nat.le_mul_of_pos_left (indexWidth q) (Nat.pow_pos hp (n := k))
  unfold rawLength
  omega

theorem destination_lt (k q p : Nat) (i : Fin (p^k)) (j : Fin (indexWidth q)) :
    destination k q i.val j.val < rawLength k q p := by
  have h := Nat.mul_le_mul_right (indexWidth q) i.isLt
  rw [Nat.succ_mul] at h
  unfold destination rawLength
  omega

def raw (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) (r : Nat) : Bool :=
  if a : r < k then C ⟨r,a⟩
  else if b : r < k+q then S ⟨r-k,by omega⟩
  else if c : r < rawLength k q p then
    let x := r-(k+q)
    have h : x / indexWidth q < p^k :=
      (Nat.div_lt_iff_lt_mul (indexWidth_pos q)).mpr (by unfold rawLength at c; unfold x; omega)
    digit (t ⟨_,h⟩) ⟨x % indexWidth q,Nat.mod_lt _ (indexWidth_pos q)⟩
  else false

variable (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q)

theorem raw_coalition (a : Fin k) : raw C S t a.val = C a := by
  rw [raw,dif_pos a.isLt]

theorem raw_target (s : Fin q) : raw C S t (k + s.val) = S s := by
  rw [raw,dif_neg (by omega),dif_pos (by omega)]
  exact congrArg S (Fin.ext (by simp))

theorem raw_destination (i : Fin (p^k)) (j : Fin (indexWidth q)) :
    raw C S t (destination k q i.val j.val) = digit (t i) j := by
  have h : k + q ≤ destination k q i.val j.val := by unfold destination; omega
  rw [raw,dif_neg (by omega),dif_neg (by omega),dif_pos (destination_lt k q p i j)]
  have offset : destination k q i.val j.val - (k+q) = indexWidth q * i.val + j.val := by
    unfold destination
    rw [Nat.mul_comm i.val]
    omega
  refine congr (congrArg digit ?_) ?_
  · apply congrArg t
    apply Fin.ext
    dsimp only
    rw [offset,Nat.mul_add_div (indexWidth_pos q),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  · apply Fin.ext
    dsimp only
    rw [offset,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

/-- Every input wire belongs to a mask or to a particular destination. -/
theorem covers (k q p : Nat) {r : Nat} (hr : r < rawLength k q p) :
    (∃ a : Fin k, r = a.val) ∨ (∃ s : Fin q, r = k + s.val) ∨
    ∃ i : Fin (p^k), ∃ j : Fin (indexWidth q), r = destination k q i.val j.val := by
  by_cases a : r < k
  · exact .inl ⟨⟨r,a⟩,rfl⟩
  by_cases b : r < k+q
  · exact .inr (.inl ⟨⟨r-k,by omega⟩,by simp; omega⟩)
  let x := r-(k+q)
  have h : x / indexWidth q < p^k :=
    (Nat.div_lt_iff_lt_mul (indexWidth_pos q)).mpr (by unfold rawLength at hr; unfold x; omega)
  refine .inr (.inr ⟨⟨_,h⟩,⟨x % indexWidth q,Nat.mod_lt _ (indexWidth_pos q)⟩,?_⟩)
  dsimp only [destination]
  rw [Nat.mul_comm (x / indexWidth q),Nat.add_assoc (k+q),Nat.div_add_mod]
  unfold x
  omega

/-- All mask bits are free. Only unused destination patterns can
prevent the prescribed prefix from representing a raw instance. -/
theorem represents (k q p : Nat) (w : Nat → Bool) :
    (∀ i : Fin (p^k), ∃ a : Fin q, ∀ j : Fin (indexWidth q),
      w (destination k q i.val j.val) = digit a j) ↔
    ∃ C S t, ∀ r < rawLength k q p, w r = raw (k := k) (q := q) (p := p) C S t r := by
  constructor
  · intro h
    obtain ⟨u,b⟩ := Classical.axiomOfChoice h
    refine ⟨fun a => w a.val,fun s => w (k+s.val),u,?_⟩
    intro r hr
    rcases covers k q p hr with ⟨a,rfl⟩|⟨s,rfl⟩|⟨i,j,rfl⟩
    · rw [raw_coalition]
    · rw [raw_target]
    · rw [raw_destination]
      exact b i j
  · rintro ⟨A,B,u,h⟩ i
    refine ⟨u i,fun j => ?_⟩
    rw [h _ (destination_lt k q p i j),raw_destination]

end ATL.CPreCircuit
