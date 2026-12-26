import ATL.Satisfiability.TreeModal

/-! Executable signed ATL transitions. Membership of a requested
successor is tested in the relation, with the original descent guard. -/
namespace ATL.TreeAutomaton.Eval
open InputFormula AlternatingTree
variable {n k p : Nat}

abbrev Bits (p : Nat) := Fin p → Bool
abbrev Code (n p : Nat) := Bool × InputFormula n p

def read (l : Bits p) : Letter p := fun i => l i = true

def subs (f : InputFormula n p) : List (InputFormula n p) :=
  f :: match f with
  | .atom _ => []
  | .neg a | .next _ a | .always _ a => subs a
  | .disj a b | .until _ a b => subs a ++ subs b

def signed (f : InputFormula n p) := (subs f).flatMap fun g => [(false,g),(true,g)]

def bits (p : Nat) : List (Bits p) :=
  (subsets (List.finRange p)).map fun l i => l.contains i

theorem bits_cover (b : Bits p) : b ∈ bits p := by
  refine List.mem_map.mpr ⟨_,filter_mem_subsets (List.finRange p) b,?_⟩
  funext i
  simp

theorem bits_count (p : Nat) : (bits p).length = 2 ^ p := by
  rw [bits,List.length_map,subsets_length,List.length_finRange]

def unpack (q : Code n p) : State n p := (q.1,q.2.decode)
noncomputable def pack (q : State n p) : Code n p := (q.1,(exists_input q.2).choose)

theorem unpack_pack (q : State n p) : unpack (pack q) = q :=
  Prod.ext rfl (exists_input q.2).choose_spec
theorem pack_unpack (q : Code n p) : pack (unpack q) = q :=
  Prod.ext rfl (decode_inj (exists_input q.2.decode).choose_spec)

theorem subs_decode (f : InputFormula n p) : (subs f).map InputFormula.decode = parts f.decode := by
  induction f <;> rw [subs,InputFormula.decode,parts] <;> simp_all [InputFormula.decode]

theorem signed_map (f : InputFormula n p) :
    (states f.decode).map pack = signed f := by
  unfold states signed
  rw [← subs_decode]
  induction subs f with
  | nil => rfl
  | cons g l ih =>
    have a : pack (false,g.decode) = (false,g) := pack_unpack (false,g)
    have b : pack (true,g.decode) = (true,g) := pack_unpack (true,g)
    simp [a,b,ih]

def good : Code n p → Bool
  | (false,.always ..) | (true,.until ..) => true
  | _ => false

theorem good_iff (q : Code n p) : good q = true ↔ invariant q.1 q.2.decode := by
  obtain ⟨b,f⟩ := q
  cases b <;> cases f <;> simp [good,InputFormula.decode,invariant]

def eval (hk : 0 < k) (l : Bits p) (R : Dir n k → Code n p → Bool) :
    Bool → InputFormula n p → Bool
  | b,.atom a => if b then !(l a) else l a
  | b,.neg g => eval hk l R (!b) g
  | false,.disj f g => eval hk l R false f || eval hk l R false g
  | true,.disj f g => eval hk l R true f && eval hk l R true g
  | b,.next A f => modalB hk A b (fun i => R i (b,f))
  | false,.always A f =>
    eval hk l R false f && modalB hk A false (fun i => R i (false,.always A f))
  | true,.always A f =>
    eval hk l R true f || modalB hk A true (fun i => R i (true,.always A f))
  | false,.until A f g =>
    eval hk l R false g || (eval hk l R false f && modalB hk A false
      (fun i => R i (false,.until A f g)))
  | true,.until A f g =>
    eval hk l R true g && (eval hk l R true f || modalB hk A true
      (fun i => R i (true,.until A f g)))

theorem eval_iff (hk : 0 < k) (l : Bits p) (R : Dir n k → Code n p → Bool)
    (b : Bool) (f : InputFormula n p) :
    eval hk l R b f = true ↔
      delta (read l) (fun i c g => R i (pack (c,g)) = true) b f.decode := by
  have eq (b : Bool) (g : InputFormula n p) : pack (b,g.decode) = (b,g) := pack_unpack (b,g)
  induction f generalizing b with
  | atom a => cases b <;> simp [eval,read,InputFormula.decode,delta]
  | neg g ih => exact ih (!b)
  | disj f g ih jh => cases b <;> simp [eval,InputFormula.decode,delta,ih,jh]
  | next A f ih => rw [eval,InputFormula.decode,delta,modal_iff]; simp only [eq]
  | always A f ih =>
    have e := eq false (.always A f)
    have t := eq true (.always A f)
    rw [InputFormula.decode] at e t
    cases b <;> simp only [eval,InputFormula.decode,delta,ih,modal_iff,Bool.and_eq_true,Bool.or_eq_true,e,t]
  | «until» A f g ih jh =>
    have e := eq false (.until A f g)
    have t := eq true (.until A f g)
    rw [InputFormula.decode] at e t
    cases b <;> simp only [eval,InputFormula.decode,delta,ih,jh,modal_iff,Bool.and_eq_true,Bool.or_eq_true,e,t]

end ATL.TreeAutomaton.Eval
