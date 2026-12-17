import ATL.Complexity.SATTypeRead

/-! Binary-input construction of the indexed local type vector. The
halt bit reports successful parsing. Elimination has not started. -/
namespace ATL.Complexity.SATBuildTypes
open Encoding SATCanvas SATCounterLayout SATTableCounter DecisionLink DecisionSeq
open SATTypeRead

def machine := SATEnumerate.machine SATTypeLoop.visit
def budget (b : Nat) := 2112*(b+5)^7 + 2^(4*b)*SATTypeLoop.price b (2^(4*b))

theorem bound (b : Nat) : budget b ≤ 2^(11*b+36) := by
  have sm : b+5 ≤ 2^(b+3) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show b+1+3 = b+3+1 by omega,Nat.pow_succ]
      omega
  let z := 2^(7*b+21)
  have p : (b+5)^7 ≤ z := by
    have h := Nat.pow_le_pow_left sm 7
    rw [← Nat.pow_mul,show (b+3)*7 = 7*b+21 by omega] at h
    exact h
  have q : 2^(4*b) ≤ z := Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^(b+3) ≤ z := Nat.pow_le_pow_right (by decide) (by omega)
  have c : SATTypeLoop.price b (2^(4*b)) ≤ 8500*z := by
    unfold SATTypeLoop.price
    omega
  have d : 2112*(b+5)^7 ≤ 2^(4*b)*(2112*z) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2112 p)
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have u := Nat.add_le_add d (Nat.mul_le_mul_left (2^(4*b)) c)
  rw [← Nat.mul_add,← Nat.add_mul] at u
  rw [show 11*b+36 = 4*b+(15+(7*b+21)) by omega,Nat.pow_add,Nat.pow_add 2 15]
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (by decide)))

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ i v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome i v ∧
      ∀ x, SATInput.parse w = some x → i = -3 ∧ v = output x := by
  obtain ⟨t,le,i,v,path,post⟩ := SATCompileRows.run w
  have cap := Nat.le_trans le (SATCompileRows.bound _)
  have a : Call SATEnumerate.prepare 0 (board (Machine.initialTape w) SATLayout.clear) t
      (SATInput.parse w).isSome i (board v SATLayout.clear) :=
    TrackProduct.call (TrackProduct.plain 16 SATStamp.size) SATLayout.clear path
  have begin := SATCounterLayout.initialTape w
  cases h : SATInput.parse w with
  | none =>
    rw [h] at a
    have p := SATCounterLayout.call (fail SATTypeLoop.machine a)
    rw [begin] at p
    exact ⟨_,Nat.le_trans cap (Nat.le_add_right ..),_,_,p,by simp⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x h
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
    rw [h] at a
    obtain ⟨_,hu,rest⟩ := SATTypeLoop.enumerate x pos
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (SATEnumerate.capacity x)
    have time := Nat.le_trans hu (Nat.mul_le_mul pow
      (show SATTypeLoop.price (encodeFormula x).length (2^(dim x)) ≤
        SATTypeLoop.price (encodeFormula x).length (2^(4*(encodeFormula x).length)) by
          unfold SATTypeLoop.price; omega))
    unfold start at rest
    have p := SATCounterLayout.call (pass a rest)
    rw [begin] at p
    exact ⟨_,Nat.add_le_add cap time,_,_,p,by simp [output]⟩

theorem complete (w : Word) :
    ∃ t ≤ 2^(11*w.length+36), machine.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        let c := machine.run w t
        c.head = -3 ∧ c.tape = output x ∧
          decode c.tape w.length = (TypeElimination.types x.tree).map (List.map SATIntervals.payload) := by
  obtain ⟨t,le,i,v,path,post⟩ := run w
  obtain ⟨halt,head,tape⟩ := DecisionLink.initial path
  refine ⟨t,Nat.le_trans le (bound _),halt,?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp hx
  exact ⟨head,tape,by rw [tape]; exact SATTypeRead.exact_types x⟩

def Solves {n : Nat} (N : Machine n space) (T : Nat → Nat) : Prop :=
  ∀ x : FormulaInput, 0 < x.players →
    ∃ t ≤ T (encodeFormula x).length, ∃ l v, Call N (-3) (output x) t x.sat l v

theorem compose {n : Nat} {N : Machine n space} {T : Nat → Nat} (h : Solves N T) :
    (follow machine N).DecidesWithin SATInput.language (fun b => 2^(11*b+36) + T b) := by
  intro w
  obtain ⟨t,le,l,v,path,post⟩ := run w
  have cap := Nat.le_trans le (bound _)
  suffices ∃ d ≤ 2^(11*w.length+36) + T w.length,
      (follow machine N).FirstHalt w d (suppliedSAT w) by
    obtain ⟨d,time,halt⟩ := this
    exact ⟨d,time,_,halt,suppliedSAT_iff w⟩
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    rw [SATInput.rejected e]
    exact ⟨t,Nat.le_trans cap (Nat.le_add_right ..),(initial (fail N path)).1⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,_,_,tail⟩ := h x pos
    rw [suppliedSAT,onFormula_encode]
    exact ⟨_,Nat.add_le_add cap hu,(initial (pass path tail)).1⟩

end ATL.Complexity.SATBuildTypes
