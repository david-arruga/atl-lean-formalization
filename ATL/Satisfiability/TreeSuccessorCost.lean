import ATL.Satisfiability.TreePool

/-! Eager construction of the two successor lists. Table membership
compares the two state structures and direction at every occurrence.
The source support test uses the same explicit comparator. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Compare
variable {n p k : Nat} {f : InputFormula n p} {c : Position n p}
  {t : Relation n p k} {a : List (Fin p)}

def letters (p : Nat) := subsets (List.finRange p)
def view (l : List (Fin p)) : Bits p := fun i => l.contains i
def moves (f : InputFormula n p) (k : Nat) := choices (signed f) (letters p) (k^n)

def support (qs : List (Code n p)) (c : Position n p) (t : Relation n p k) :=
  reduce true (fun z => join (findCode c.onSet z.1) (findCode qs z.2.2)) t

def supportCost (n m h d : Nat) :=
  let v := findCost n m h
  loop (h * (d*h)) (v+v+1)

theorem support_spec (b : Sound f c) (j : (a,t) ∈ moves f k) :
    Pays (support (signed f) c t)
      (t.all (fun z => has c.onSet z.1 && has (signed f) z.2.2))
      (supportCost n f.decode.nodeCount (signed f).length (k^n)) :=
  all_spec (relation_size j) (fun z _ =>
    (find_spec b.1 z.1).join (find_spec (states_small f) z.2.2))

def hit (xs : List (Code n p)) (t : Relation n p k) (i : Dir n k) (y : Code n p) :=
  reduce false (fun q => findTriple t (q,i,y)) xs

def hitCost (n m h d : Nat) :=
  loop h (h * (d*h) * (triplePrice n m + 1) + 1)

/-- This instance of containment is selected before substituting Code
for the abstract state type in Data.sendB. -/
def arc {Q : Type} [DecidableEq Q] {d : Nat} (t : Table Q d) (i : Fin d) (x y : Q) :=
  t.contains (x,i,y)

theorem hit_spec {xs : List (Code n p)} (b : Small f xs) (j : (a,t) ∈ moves f k)
    (i : Dir n k) (y : Code n p) :
    Pays (hit xs t i y) (xs.any fun x => arc t i x y)
      (hitCost n f.decode.nodeCount (signed f).length (k^n)) := by
  apply any_spec b.1
  intro x _
  refine ⟨?_,Nat.le_trans (findTriple_le j (x,i,y))
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (relation_size j)))⟩
  apply Bool.eq_iff_iff.mpr
  simp only [findTriple_out,arc,List.contains_iff_mem]

def send (qs : List (Code n p)) (c : Position n p) (t : Relation n p k)
    (i : Dir n k) : Bill (Position n p) :=
  let track := if c.waitSet.isEmpty then c.onSet else c.waitSet
  let u := keep (hit c.onSet t i) qs
  let v := keep (fun y => join ⟨!good y,2⟩ (hit track t i y)) qs
  ⟨⟨u.out,v.out⟩,u.probes + v.probes + 3⟩

def sendCost (n m h d : Nat) :=
  let v := hitCost n m h d
  loop h v + loop h (2+v+1) + 3

theorem send_spec (hk : 0 < k) (b : Sound f c) (j : (a,t) ∈ moves f k) (i : Dir n k) :
    Pays (send (signed f) c t i) ((data hk f).sendB c t i)
      (sendCost n f.decode.nodeCount (signed f).length (k^n)) := by
  let track := if c.waitSet.isEmpty then c.onSet else c.waitSet
  have tr : Small f track := by unfold track; split; exact b.1; exact b.2
  have u := keep_spec (Nat.le_refl (signed f).length) (fun y _ => hit_spec b.1 j i y)
  have v := keep_spec (Nat.le_refl (signed f).length) (fun y _ =>
    Pays.join (show Pays (⟨!good y,2⟩ : Bill Bool) (!good y) 2 from ⟨rfl,Nat.le_refl _⟩)
      (hit_spec tr j i y))
  exact ⟨congr (congrArg Cell.mk u.1) v.1,Nat.add_le_add_right (Nat.add_le_add u.2 v.2) _⟩

def child (qs : List (Code n p)) (ys : Positions n p) (c : Position n p)
    (t : Relation n p k) (i : Dir n k) :=
  (send qs c t i).bind (lookup ys)

def childCost (n m h d : Nat) := sendCost n m h d + lookupCost n m h

theorem child_spec (hk : 0 < k) {ys : Positions n p} (u : Pool f ys)
    (b : Sound f c) (j : (a,t) ∈ moves f k) (i : Dir n k) :
    Pays (child (signed f) ys c t i) (Data.member ys ((data hk f).sendB c t i))
      (childCost n f.decode.nodeCount (signed f).length (k^n)) :=
  (send_spec hk b j i).thenDo (lookup_spec u (send_sound hk f c t i))

end ATL.TreeAutomaton.Eval.Run
