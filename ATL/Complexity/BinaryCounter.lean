import ATL.Complexity.WorkSpace

/-! Silent subroutines on a delimited little-endian work-tape register. -/
namespace ATL.Complexity
namespace Transducer

variable {n a : Nat} {w : List Bool}

/-- A nonempty segment. Both endpoints count towards the inclusive bounds. -/
inductive Silent (M : Transducer n a) (lo hi : Nat) :
    Internal n a w → Internal n a w → Prop where
  | step {x y} (left : lo ≤ x.head) (right : x.head ≤ hi)
      (left' : lo ≤ y.head) (right' : y.head ≤ hi)
      (tick : M.tick x = (y,none)) : Silent M lo hi x y
  | trans {x y z} : Silent M lo hi x y → Silent M lo hi y z → Silent M lo hi x z

def advance (M : Transducer n a) (x : Internal n a w) : Nat → Internal n a w
  | 0 => x
  | t+1 => (M.tick (M.advance x t)).1

theorem advance_add (M : Transducer n a) (x : Internal n a w) (t s : Nat) :
    M.advance x (t+s) = M.advance (M.advance x t) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.add_succ, advance, ih]; rfl

theorem Silent.execution {M : Transducer n a} {lo hi : Nat} {x y : Internal n a w}
    (h : Silent M lo hi x y) :
    ∃ t, M.advance x t = y ∧
      (∀ s ≤ t, lo ≤ (M.advance x s).head ∧ (M.advance x s).head ≤ hi) ∧
      ∀ s < t, (M.tick (M.advance x s)).2 = none := by
  induction h with
  | step l r l' r' e =>
    refine ⟨1,by rw [advance,advance,e],?_,?_⟩
    · intro s hs
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · exact ⟨l,r⟩
      · rw [advance,advance,e]
        exact ⟨l',r'⟩
    · intro s hs
      have : s = 0 := by omega
      rw [this,advance,e]
  | trans _ _ hx hy =>
    obtain ⟨t,et,bt,ot⟩ := hx
    obtain ⟨u,eu,bu,ou⟩ := hy
    refine ⟨t+u,by rw [advance_add,et,eu],?_,?_⟩
    · intro s hs
      by_cases h : s ≤ t
      · exact bt _ h
      rw [← Nat.add_sub_of_le (show t ≤ s by omega),advance_add,et]
      exact bu _ (by omega)
    · intro s hs
      by_cases h : s < t
      · exact ot _ h
      rw [← Nat.add_sub_of_le (show t ≤ s by omega),advance_add,et]
      exact ou _ (by omega)

end Transducer

namespace BinaryCounter
open Transducer

/-- True selects increment. False selects a nondestructive zero test. -/
def digits (inc : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (if inc then !b else b) :: (if b = inc then digits inc bs else bs)

def value : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

theorem width (inc : Bool) (bs : List Bool) : (digits inc bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [digits,List.length_cons]; split <;> simp [ih]

theorem test_digits (bs : List Bool) : digits false bs = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [digits,ih]

def flag (inc : Bool) : List Bool → Bool
  | [] => true
  | b :: bs => if b = inc then flag inc bs else false

theorem zero_iff (bs : List Bool) : flag false bs = true ↔ value bs = 0 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [value,flag,ih] <;> omega

theorem fits (bs : List Bool) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [value,Nat.pow_succ] <;> omega

theorem increment (bs : List Bool) :
    value (digits true bs) + (flag true bs).toNat * 2 ^ bs.length = value bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [digits,flag,value,Nat.pow_succ,← Nat.mul_assoc]
    all_goals omega

theorem overflow_iff (bs : List Bool) :
    flag true bs = true ↔ value bs + 1 = 2 ^ bs.length := by
  have h := increment bs
  have hv := fits bs
  have hd := fits (digits true bs)
  rw [width] at hd
  cases e : flag true bs <;> simp [e] at h ⊢ <;> omega

abbrev Tape := Nat → Symbol 1

def put (t : Tape) (j : Nat) (s : Symbol 1) : Tape := fun i => if i = j then s else t i

def body (j : Nat) : List Bool → Tape → Tape
  | [], t => put t j .blank
  | b :: bs, t => body (j+1) bs (put t j (.input b))

def layout (p : Nat) (bs : List Bool) (t : Tape) : Tape :=
  body (p+1) bs (put t p (.work 0))

theorem outside (j : Nat) (bs : List Bool) (t : Tape) (i : Nat)
    (h : i < j ∨ j + bs.length < i) : body j bs t i = t i := by
  induction bs generalizing j t with
  | nil => simp [body,put,show i ≠ j by simp at h; omega]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [body,ih _ _ (by omega)]
    simp [put,show i ≠ j by omega]

theorem frame (p : Nat) (bs : List Bool) (t : Tape) (i : Nat)
    (h : i < p ∨ p + bs.length + 1 < i) : layout p bs t i = t i := by
  unfold layout
  rw [outside _ _ _ _ (by omega)]
  simp [put,show i ≠ p by omega]

private theorem overwrite (j : Nat) (bs : List Bool) (t : Tape) (i : Nat)
    (s r : Symbol 1) (h : i < j) :
    put (body j bs (put t i s)) i r = body j bs (put t i r) := by
  funext k
  by_cases e : k = i
  · subst k
    rw [outside j bs (put t i r) i (.inl h)]
    simp [put]
  simp only [put,if_neg e]
  induction bs generalizing j t with
  | nil => simp [body,put,e]
  | cons b bs ih =>
    have comm (v : Symbol 1) :
        put (put t i v) j (.input b) = put (put t j (.input b)) i v := by
      funext x
      by_cases u : x = i
      · subst x; simp [put,Nat.ne_of_lt h]
      simp [put,u]
    change body j (b::bs) (put t i s) k = body j (b::bs) (put t i r) k
    rw [body,body,comm,comm]
    exact ih _ _ (by omega)


def back (f : Bool) : Fin 6 := if f then 3 else 2
def done (f : Bool) : Fin 6 := if f then 5 else 4

def command (inc : Bool) (q : Fin 6) (s : Symbol 1) : Command 6 1 :=
  if q = 0 then ⟨1,.stay,s,.right,none⟩
  else if q = 1 then
    match s with
    | .input b => ⟨if b = inc then 1 else back false,.stay,
        .input (if inc then !b else b),if b = inc then .right else .left,none⟩
    | _ => ⟨back true,.stay,s,.left,none⟩
  else
    match s with
    | .work _ => ⟨done (q == 3),.stay,s,.stay,none⟩
    | _ => ⟨q,.stay,s,.left,none⟩

def machine (inc : Bool) : Transducer 6 1 :=
  ⟨0,fun q => decide (4 ≤ q.val),fun q _ => command inc q⟩

variable {w : List Bool} (i : Position w)

def cfg (q : Fin 6) (j : Nat) (t : Tape) : Internal 6 1 w := ⟨q,i,j,t⟩

private theorem same (t : Tape) (j : Nat) (s : Symbol 1) (e : t j = s) :
    put t j s = t := by
  funext k
  by_cases h : k = j <;> simp [put,h,e]

private theorem tick_at (inc : Bool) (q : Fin 6) (j : Nat) (t : Tape)
    (s : Symbol 1) (h : q.val < 4) (e : t j = s) :
    (machine inc).tick (cfg i q j t) =
      let c := command inc q s
      (cfg i c.target (move j c.workMove) (put t j c.write),c.emit) := by
  simp only [tick,machine,cfg,decide_eq_true_eq,if_neg (Nat.not_le_of_lt h),e]
  unfold command
  split
  · rfl
  split <;> cases s <;> rfl

private theorem scan (inc : Bool) (bs : List Bool) (t : Tape) (p j hi : Nat)
    (l : p < j) (r : j + bs.length ≤ hi) :
    Silent (machine inc) p hi (cfg i 1 j (body j bs t))
      (cfg i (back (flag inc bs)) (j-1) (body j (digits inc bs) t)) := by
  induction bs generalizing j t with
  | nil =>
    have e : body j [] t j = .blank := by simp [body,put]
    refine .step (by exact Nat.le_of_lt l) (by exact r)
      (show p ≤ j-1 by omega) (show j-1 ≤ hi by omega) ?_
    rw [tick_at i inc _ _ _ _ (by decide) e]
    change (cfg i (back true) (j-1) (put (body j [] t) j .blank),none) = _
    rw [same _ _ _ e]
    rfl
  | cons b bs ih =>
    simp only [List.length_cons] at r
    have e (b : Bool) : body j (b::bs) t j = .input b := by
      rw [body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    let d := if inc then !b else b
    have setBit : put (body j (b::bs) t) j (.input d) = body j (d::bs) t :=
      overwrite _ _ _ _ _ _ (Nat.lt_succ_self j)
    by_cases h : b = inc
    · have a : Silent (machine inc) p hi (cfg i 1 j (body j (b::bs) t))
          (cfg i 1 (j+1) (body j (d::bs) t)) := by
        refine .step (Nat.le_of_lt l) (show j ≤ hi by omega)
          (show p ≤ j+1 by omega) (show j+1 ≤ hi by omega) ?_
        rw [tick_at i inc _ _ _ _ (by decide) (e b)]
        simp only [command,show (1 : Fin 6) ≠ 0 by decide,if_false,if_true,h,move]
        subst b
        rw [← setBit]
      have mid := ih (put t j (.input d)) (j+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at mid
      apply (a.trans mid).trans
      refine .step (show p ≤ j by omega) (show j ≤ hi by omega)
        (show p ≤ j-1 by omega) (show j-1 ≤ hi by omega) ?_
      let u := body (j+1) (digits inc bs) (put t j (.input d))
      have ed : u j = .input d := by
        unfold u
        rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
        simp [put]
      rw [tick_at i inc _ _ _ _ (by cases flag inc bs <;> decide) ed]
      simp only [flag,digits,if_pos h]
      cases flag inc bs <;>
        change (cfg i _ (j-1) (put u j (.input d)),none) = _ <;>
        rw [same _ _ _ ed] <;> rfl
    · refine .step (Nat.le_of_lt l) (show j ≤ hi by omega)
        (show p ≤ j-1 by omega) (show j-1 ≤ hi by omega) ?_
      rw [tick_at i inc _ _ _ _ (by decide) (e b)]
      simp only [flag,digits,command,show (1 : Fin 6) ≠ 0 by decide,if_false,if_true,h,move]
      rw [← setBit]


theorem succ_of_no_overflow (bs : List Bool) (h : flag true bs = false) :
    value (digits true bs) = value bs + 1 := by
  simpa [h] using increment bs

theorem wrap (bs : List Bool) (h : flag true bs = true) :
    value (digits true bs) = 0 := by
  have e := increment bs
  rw [h, Bool.toNat_true, Nat.one_mul, (overflow_iff bs).mp h] at e
  omega

private theorem marker (p : Nat) (bs : List Bool) (t : Tape) :
    layout p bs t p = .work 0 := by
  unfold layout
  rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]

/-- The subroutine starts and ends on the left marker, preserving the
input position. Even the empty register has two delimiter cells. -/
theorem segment (inc : Bool) (p : Nat) (bs : List Bool) (t : Tape) :
    Silent (machine inc) p (p + bs.length + 1)
      (cfg i 0 p (layout p bs t))
      (cfg i (done (flag inc bs)) p (layout p (digits inc bs) t)) := by
  have entry : Silent (machine inc) p (p + bs.length + 1)
      (cfg i 0 p (layout p bs t)) (cfg i 1 (p+1) (layout p bs t)) := by
    refine .step (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega)
      (Nat.le_succ _) (show p+1 ≤ p + bs.length + 1 by omega) ?_
    rw [tick_at i inc _ _ _ _ (by decide) (marker p bs t)]
    change (cfg i 1 (p+1) (put (layout p bs t) p (.work 0)),none) = _
    rw [same _ _ _ (marker p bs t)]
  have mid := scan i inc bs (put t p (.work 0)) p (p+1) (p + bs.length + 1)
    (Nat.lt_succ_self p) (by omega)
  rw [Nat.add_sub_cancel] at mid
  apply (entry.trans mid).trans
  refine .step (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega)
    (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega) ?_
  have e := marker p (digits inc bs) t
  unfold layout at e
  rw [tick_at i inc _ _ _ _ (by cases flag inc bs <;> decide) e]
  cases flag inc bs <;>
    change (cfg i _ p (put (layout p (digits inc bs) t) p (.work 0)),none) = _ <;>
    rw [same _ _ _ (marker p (digits inc bs) t)] <;> rfl

theorem halts (inc : Bool) (p : Nat) (bs : List Bool) (t : Tape) :
    let M := machine inc
    let x := cfg i 0 p (layout p bs t)
    ∃ k, M.advance x k = cfg i (done (flag inc bs)) p (layout p (digits inc bs) t) ∧
      M.halt (M.advance x k).control = true ∧
      (∀ s ≤ k, p ≤ (M.advance x s).head ∧ (M.advance x s).head < p + bs.length + 2) ∧
      ∀ s < k, (M.tick (M.advance x s)).2 = none := by
  obtain ⟨k,e,b,o⟩ := (segment i inc p bs t).execution
  refine ⟨k,e,?_,fun s h => ⟨(b s h).1,Nat.lt_succ_of_le (b s h).2⟩,o⟩
  rw [e]
  cases flag inc bs <;> rfl

end BinaryCounter
end ATL.Complexity
