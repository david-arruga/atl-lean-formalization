import ATL.Encoding.ListedCarry

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

/-- A zero upper bound still occupies one digit in the wire format. -/
def pad : Word → Word
  | [] => [false]
  | b :: u => b :: u

theorem pad_value (u : Word) : number (pad u) = number u := by
  cases u <;> rfl

theorem pad_length (u : Word) : (pad u).length = max 1 u.length := by
  cases u <;> simp [pad]

theorem width_eq (q : Nat) :
    (pad (build (q-1)).digits).length = indexWidth q := by
  let u := (build (q-1)).digits
  have v : number u = q-1 := value_build _
  have lt : number (pad u) < 2^(pad u).length := by
    simpa [number] using width (pad u).reverse
  rw [pad_value,v] at lt
  have pos : 0 < (pad u).length := by rw [pad_length]; omega
  have hi := (minimal_build (q-1)) (indexWidth q) (by rw [value_build]; exact bound_width q)
  have lo := (indexWidth_le_iff q _).mpr ⟨pos,by omega⟩
  apply Nat.le_antisymm _ lo
  rw [pad_length]
  exact Nat.max_le.mpr ⟨indexWidth_pos _,hi⟩

theorem limit_eq (q : Nat) : pad (build (q-1)).digits = limit q := by
  apply List.reverse_inj.mp
  apply ATL.Complexity.IndexOrder.unique
  · rw [List.length_reverse,List.length_reverse,width_eq,limit,prepare_size]
  · change number (pad _) = _
    rw [pad_value,value_build,limit_value]

structure Cache (q : Nat) where
  size : Nat
  top : Word
  size_eq : size = indexWidth q
  top_eq : top = limit q

def make (q : Nat) (prev : Word) (e : prev = (build (q-1)).digits) : Cache q :=
  let v := pad prev
  ⟨v.length,v,by rw [show v = pad prev from rfl,e,width_eq],
    by rw [show v = pad prev from rfl,e,limit_eq]⟩

def finish {q : Nat} (c : Cache q) (u : Word) (h : u.length = c.size) : Option (Fin q) :=
  let x := accumulate u
  if ok : (compareDigits x.digits c.top true).1 = true ∧ q ≠ 0 then
    some ⟨x.number,by
      have yes : (Arithmetic.check q (accumulate u)).1 = true := by
        rw [Arithmetic.check,← c.top_eq]; exact ok.1
      have le := (check_ok q u (h.trans c.size_eq)).mp yes
      have := ok.2
      simp only [x,representation]
      omega⟩
  else none

def cached {q : Nat} (c : Cache q) (w : Word) : Job (Fin q) :=
  let j := prefixWork false c.size w
  let out := match h : j.trace.out.1 with
    | none => none
    | some (u,r) => (finish c u (cut_size _ _ _ _ h)).map fun i => (i,r)
  ⟨⟨(out,1),j.trace.bits,0⟩,j.work⟩

theorem cached_eq {q : Nat} (c : Cache q) : cached c = idx q := by
  obtain ⟨s,t,rfl,rfl⟩ := c
  rfl

end ATL.Encoding.Listed.Wire.Pull.Header
