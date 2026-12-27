import ATL.Complexity.ATSFlagBoundedProducer

/-! The sequential bank contains one triple array per level.
Local names precede earlier-answer names. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT Access
variable {X : Type} {C : Context X} {m n p : X → Nat}

def number {m p : Nat} : Var m p → Nat
  | .inl i => i.val
  | .inr i => m+i.val

theorem injective {m p : Nat} (a b : Var m p) : number a = number b ↔ a = b := by
  cases a <;> cases b <;> simp [number,Fin.ext_iff] <;> omega

def item {m p : Nat} (l : Var m p × Bool) := atom (number l.1) l.2

def packet {m p : Nat} (c : Link.Triple m p) :=
  sequence id ((List.finRange 3).map (fun i => item (c i)))

def rows {m n p : Nat} (g : Instance m n p) (r : Fin p) :=
  (List.finRange n).map (fun j => packet (g.clause r j))

def bank {m n p : Nat} (g : Instance m n p) :=
  (List.finRange p).map (rows g)

structure Ready (C : Context X) (g : (x : X) → Instance (m x) (n x) (p x)) : Prop where
  vars : Num C m
  count : Num C n
  period : Num C p
  data : ArrayOf C (sequence id) (fun x => bank (g x))

variable {g : (x : X) → Instance (m x) (n x) (p x)}

theorem Ready.up (a : Ready C g) {l : X → Nat} (h : Num C l) :
    Ready (extend h) (m:=fun t => m t.1) (n:=fun t => n t.1) (p:=fun t => p t.1)
      (fun t => g t.1) :=
  ⟨lift h a.vars,lift h a.count,lift h a.period,lift h a.data⟩

theorem Ready.fetch (a : Ready C g) {r : (x : X) → Fin (p x)}
    {j : (x : X) → Fin (n x)} (u : Num C (fun x => (r x).val))
    (v : Num C (fun x => (j x).val)) (i : Fin 3) :
    Emit C (fun x => item ((g x).clause (r x) (j x) i)) := by
  have b := get a.data u (by intro x; simp [bank])
  have t : ArrayOf C id (fun x => rows (g x) (r x)) := by
    simpa [bank,ArrayOf] using b
  have d := get t v (by intro x; simp [rows])
  have f : ArrayOf C id (fun x => (List.finRange 3).map
      (fun k => item ((g x).clause (r x) (j x) k))) := by
    simpa [rows,packet,ArrayOf] using d
  have e := get f (constant C i.val) (by intro x; simp)
  simpa using e

end ATL.Complexity.ATSRetained.Family.Level
