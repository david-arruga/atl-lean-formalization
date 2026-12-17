import ATL.Complexity.SATVisit

/-! Reverse traversal for one descriptor. The anchor survives every
comparison. Early rejection and exhaustion both return to the anchor. -/
namespace ATL.Complexity.SATPrior
open Encoding SATPins SATTracks DecisionLink DecisionSeq SATSite SATVirtual SATFlags
open SATVisit RemainingMarks

def back := TrackProduct.lift out SATEarlier.prev
abbrev Proc := Σ n, Machine n space
def cycle (k : Kind) : Proc := ⟨_,DecisionCycle.loop (checker k) back⟩
abbrev loop (k : Kind) := (cycle k).2
def wrap {n : Nat} (M : Machine n space) := follow (TrackProduct.lift out (keep (SATPins.write .left true .stay)))
  (BooleanLink.machine (fun b _ => b) M (TrackProduct.lift out SATFresh.releasePin))

def machine (k : Kind) := wrap (loop k)

def cost (n : Nat) := SATVisit.price n + n + 6
def budget (n : Nat) := 1 + ((n+1)*cost n + (n+5))

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

def fresh (e : Entry) := (SATFresh.prior x e.addr).all (different x e)
def tape := TrackProduct.joinTape out (track x) (SATFresh.clean s)

theorem previous (i : Nat) {j l : Int} {t : Nat} {b : Bool}
    (h : Call PreviousMark.machine j s t b l s) :
    Call back j (bank x i) t b l (bank x i) :=
  TrackProduct.call out (track x) (SATEarlier.previous x i h)

theorem search (pos : 0 < x.players) (e : Entry) (he : e ∈ entries x)
    (js : List Nat) (j : Nat) (le : j ≤ e.addr) (mj : Mark x j) (h : Pending s j js) :
    ∃ t ≤ (js.length+1)*cost B, ∃ l : Int, -3 ≤ l ∧ l ≤ j ∧
      Call (loop e.kind) j (bank x e.addr) t
        (((e.addr == j) || different x e j) && js.all (different x e)) l (bank x e.addr) := by
  induction js generalizing j with
  | nil | cons k ks ih =>
    obtain ⟨_,hu,read⟩ := SATVisit.inspect x pos e he j mj
    obtain ⟨lj,hj⟩ := SATLocate.bounds x j mj
    rw [Nat.succ_mul]
    cases c : ((e.addr == j) || different x e j) with
    | false =>
      rw [c] at read
      exact ⟨_,by unfold cost; omega,j,by omega,by omega,DecisionCycle.reject back read⟩
    | true =>
      rw [c] at read
      rw [Bool.true_and]
      first
      | exact ⟨_,by unfold cost; omega,-3,by omega,by omega,
          DecisionCycle.done read (previous x e.addr (done h))⟩
      | obtain ⟨move,tail,lt⟩ := RemainingMarks.step h
        have mk := (h.exactMarks k (by omega) (by omega)).mpr ⟨k,by simp,rfl⟩
        obtain ⟨_,hv,l,lo,up,path⟩ := ih k (by omega) mk tail
        rw [show (e.addr == k) = false by simp; omega,Bool.false_or] at path
        rw [List.all_cons]
        refine ⟨_,?_,l,lo,by omega,DecisionCycle.again read (previous x e.addr move) path⟩
        rw [List.length_cons]
        unfold cost at hv ⊢
        omega

theorem close {n : Nat} (M : Machine n space) (e : Entry) (h : e ∈ entries x)
    (path : ∃ t ≤ ((SATFresh.prior x e.addr).length+1)*cost B, ∃ l : Int,
      -3 ≤ l ∧ l ≤ e.addr ∧ Call M e.addr (bank x e.addr) t (fresh x e) l (bank x e.addr)) :
    ∃ t ≤ budget B, Call (wrap M) e.addr (tape x) t (fresh x e) e.addr (tape x) := by
  obtain ⟨_,u,_⟩ := SATEntryTest.site h
  have le := Nat.le_trans (Nat.le_add_right e.addr 3) (Nat.le_trans u.bounds.1 u.bounds.2)
  have begin : Call (TrackProduct.lift out (keep (SATPins.write .left true .stay))) e.addr
      (tape x) 1 true e.addr (bank x e.addr) := TrackProduct.call out (track x) (keeping empty (SATTrial.put x empty .left e.addr rfl))
  obtain ⟨t,ht,l,low,high,path⟩ := path
  have last : Call (TrackProduct.lift out SATFresh.releasePin) l (bank x e.addr)
      ((e.addr-l).toNat+1+1) true e.addr (tape x) := TrackProduct.call out (track x) (SATFresh.returnTo x e.addr l high)
  have finish := BooleanLink.call (fun b _ => b) path last
  have size : (SATFresh.prior x e.addr).length ≤ B := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [SATMarks.size,encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    omega
  have cap : t ≤ (B+1)*cost B := Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
  exact ⟨_,by unfold budget; omega,pass begin finish⟩

theorem call (pos : 0 < x.players) (e : Entry) (h : e ∈ entries x) :
    ∃ t ≤ budget B, Call (machine e.kind) e.addr (tape x) t (fresh x e) e.addr (tape x) := by
  obtain ⟨_,u,_⟩ := SATEntryTest.site h
  have le := Nat.le_trans (Nat.le_add_right e.addr 3) (Nat.le_trans u.bounds.1 u.bounds.2)
  have path := search x pos e h _ e.addr (Nat.le_refl _) u.1 (SATFresh.pending x e.addr le)
  rw [beq_self_eq_true,Bool.true_or,Bool.true_and] at path
  exact close x (loop e.kind) e h path

end ATL.Complexity.SATPrior
