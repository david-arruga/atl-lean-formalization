import ATL.Complexity.HardLogic

/-! A field is a sequence of propositions in little-endian order.
Only the prefix below the declared width is consulted. -/
namespace ATL.Complexity.HardField
open HardLogic

variable {p : Nat}
abbrev Field (p : Nat) := Nat → Fin p

def literal (a : Fin p) (b : Bool) : F p := if b then .atom a else .neg (.atom a)
def uniform (f : Field p) (i : Nat) (b : Bool) :=
  every (f 0) (List.range i) fun j => literal (f j) b
def equals (f : Field p) (d x : Nat) :=
  every (f 0) (List.range d) fun j => literal (f j) (x.testBit j)

def flip (g h : F p) := both (imp h (.neg g)) (imp (.neg h) g)
def change (f : Field p) (i : Nat) (up : Bool) :=
  flip (.atom (f i)) (uniform f i up)

variable {S : Type} (G : Graph S p) (s : S) (f : Field p) (d x : Nat)

def Holds := ∀ j < d, G.label s (f j) ↔ x.testBit j = true

theorem exists_value : ∃ v < 2^d, Holds G s f d v := by
  obtain ⟨v,hv,h⟩ := HardAddress.represent (fun i => G.label s (f i)) d
  exact ⟨v,hv,fun j l => (h j l).symm⟩

theorem same {y : Nat} (h : Holds G s f d x) (g : Holds G s f d y)
    (hx : x < 2^d) (hy : y < 2^d) : x = y :=
  HardBits.unique hx hy fun j lt => Bool.eq_iff_iff.mpr ((h j lt).symm.trans (g j lt))

theorem literal_iff (a : Fin p) (b : Bool) :
    sat G s (literal a b) ↔ (G.label s a ↔ b = true) := by cases b <;> simp [literal]

theorem equals_iff (y : Nat) (h : Holds G s f d x) (hx : x < 2^d) (hy : y < 2^d) :
    sat G s (equals f d y) ↔ x = y := by
  simp only [equals,all_iff,List.mem_range,literal_iff]
  exact ⟨fun g => same G s f d x h g hx hy,by rintro rfl; exact h⟩

theorem uniform_iff (h : Holds G s f d x) (i : Nat) (le : i ≤ d) (b : Bool) :
    sat G s (uniform f i b) ↔ HardBits.lower x i b = true := by
  simp only [uniform,all_iff,List.mem_range,literal_iff,HardBits.lower,List.all_eq_true,beq_iff_eq]
  exact forall_congr' fun j => forall_congr' fun lt => by
    rw [h j (by omega),Bool.eq_iff_iff (a := x.testBit j) (b := b)]

theorem change_iff (h : Holds G s f d x) (j : Nat) (lt : j < d) (b : Bool) :
    sat G s (change f j b) ↔ (x.testBit j ^^ HardBits.lower x j b) = true := by
  simp only [change,flip,conj,implies,neg,atom,h j lt,uniform_iff G s f d x h j (by omega) b]
  cases x.testBit j <;> cases HardBits.lower x j b <;> decide

end ATL.Complexity.HardField
