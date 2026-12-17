import ATL.Complexity.SATGuard

/-! Equality of generated words. The machine is chosen from sixteen
fixed programs. No formula, address or player count enters its code. -/
namespace ATL.Complexity.SATDispatch
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATIntervals SATGuard

def no : Program := ⟨_,DecisionSeq.stop width false⟩
def negBody (A D : Program) := guard A notTag (body (down A) D)
def negNext (A D : Program) := guard A notTag (step (down A) D)

def choose (A D : Program) : Kind → Kind → Program
  | .plain,.negative => negBody A D
  | .negative,.plain => negBody D A
  | .plain,.step | .negative,.negStep => step A D
  | .step,.plain | .negStep,.negative => step D A
  | .plain,.negStep => negNext A D
  | .negStep,.plain => negNext D A
  | .step,.negative | .step,.negStep | .negative,.step | .negStep,.step => no
  | _,_ => body A D

def budget (n : Nat) :=
  let c := 2*n+7
  c+3+price n (c+(n+1)) c

variable {x : FormulaInput} {p : Pins} {A D : Program} {i j : Nat}
local notation "B" => List.length (encodeFormula x)
local notation "C" => (2*B+7)
local notation "F" => InputFormula x.players x.atoms

theorem same {f g : F} {k : Kind} (h : k ∈ kinds (payload f)) (l : k ∈ kinds (payload g)) :
    (render x.players (payload f) k == render x.players (payload g) k) =
    (payload f == payload g) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  refine ⟨fun a => ?_,fun e => by rw [e]⟩
  have aux (gen : k = .step ∨ k = .negStep)
      (e : mask x.players (payload f) ++ payload f = mask x.players (payload g) ++ payload g) :
      payload f = payload g := by
    have := SATMask.wide h gen
    have := SATMask.wide l gen
    exact (List.append_inj e (by simp [mask]; omega)).2
  cases k with
  | plain => exact a
  | negative => exact List.append_cancel_left a
  | step => exact aux (.inl rfl) (List.append_cancel_left a)
  | negStep => exact aux (.inr rfl) (List.append_cancel_left (List.append_cancel_left a))

theorem negative {f g : F} (pos : 0 < x.players)
    (hi : Hits x p A i C) (hj : Hits x p D j C) (u : At x i f) (v : At x j g) :
    Tests x p (negBody A D) (payload f == render x.players (payload g) .negative) (budget B) :=
  raise (SATGuard.neg hi u (fun _ a b => bodies pos a hj b v))
    (by simp only [budget,price,cost]; omega)

theorem continuation {f g : F} {k : Kind} (pos : 0 < x.players)
    (hi : Hits x p A i C) (hj : Hits x p D j C) (u : At x i f) (v : At x j g)
    (l : k ∈ kinds (payload g)) (gen : k = .step ∨ k = .negStep) :
    Tests x p (step A D) (payload f == render x.players (payload g) .step) (budget B) :=
  raise (SATGuard.next pos hi hj u v l gen) (by simp only [budget,price,cost]; omega)

theorem nested {f g : F} (pos : 0 < x.players)
    (hi : Hits x p A i C) (hj : Hits x p D j C) (u : At x i f) (v : At x j g)
    (l : Kind.negStep ∈ kinds (payload g)) :
    Tests x p (negNext A D) (payload f == render x.players (payload g) .negStep) (budget B) :=
  SATGuard.neg hi u (fun _ a b => SATGuard.next pos a hj b v l (.inr rfl))

private theorem swapEq (a b : Word) : (a == b) = (b == a) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,eq_comm]

theorem dispatch {f g : F} {k l : Kind} (pos : 0 < x.players)
    (hi : Hits x p A i C) (hj : Hits x p D j C) (u : At x i f) (v : At x j g)
    (h : k ∈ kinds (payload f)) (r : l ∈ kinds (payload g)) :
    Tests x p (choose A D k l)
      (render x.players (payload f) k == render x.players (payload g) l) (budget B) := by
  have zero : Tests x p no false (budget B) :=
    fun m hm => ⟨0,Nat.zero_le _,m,hm,stopped _ _ false⟩
  have eq {a : Kind} (ha : a ∈ kinds (payload f)) (hb : a ∈ kinds (payload g)) :
      Tests x p (body A D) (render x.players (payload f) a == render x.players (payload g) a)
        (budget B) := by
    rw [same ha hb]
    exact raise (bodies pos hi hj u v) (by simp only [budget,price,cost]; omega)
  cases k <;> cases l <;> simp only [choose]
  · exact eq h r
  · exact negative pos hi hj u v
  · exact continuation pos hi hj u v r (.inl rfl)
  · exact nested pos hi hj u v r
  · rw [swapEq]; exact negative pos hj hi v u
  · exact eq h r
  · exact zero
  · simpa only [render,notTag,List.cons_append,List.nil_append,List.cons_beq_cons,
      beq_self_eq_true,Bool.true_and] using continuation pos hi hj u v r (.inr rfl)
  · rw [swapEq]; exact continuation pos hj hi v u h (.inl rfl)
  · exact zero
  · exact eq h r
  · exact zero
  · rw [swapEq]; exact nested pos hj hi v u h
  · rw [swapEq]
    simpa only [render,notTag,List.cons_append,List.nil_append,List.cons_beq_cons,
      beq_self_eq_true,Bool.true_and] using continuation pos hj hi v u h (.inr rfl)
  · exact zero
  · exact eq h r

end ATL.Complexity.SATDispatch
