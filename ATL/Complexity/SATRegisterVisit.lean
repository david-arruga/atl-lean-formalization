import ATL.Complexity.SATRegisterCursor

/-! Call a visitor on a found descriptor. A visitor expecting free
pins can release the index and reconstruct it after either answer. -/
namespace ATL.Complexity.SATRegisterVisit
open Encoding SATCanvas SATChildView SATRegisterAddress SATRegisterCursor
open SATRegisterEqual SATRegisterFind SATSlotCoverage SATSlotLogic DecisionLink DecisionSeq

def free (M : Test) : Test :=
  ⟨_,follow SATRegisterWrite.release
    (BooleanLink.machine (fun y _ => y) M.2 SATRegisterWrite.storeRank)⟩
def freeCost (n c : Nat) := 4*n+17+c+budget n

variable (x : FormulaInput) (a b : Ink) (M : Test) (f : Index x → Bool) (C : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "T" => input x a b

def Visits := ∀ j i g, Address x j i g → Runs M i (T j.val) (f j) C
def Plain := ∀ j i g, Address x j i g →
  Runs M i (SATRegisterTape.tape x a b SATPins.empty) (f j) C

theorem adapt (h : Plain x a b M f C) : Visits x a b (free M) f (freeCost B C) := by
  intro j i g e
  have cap := capacity x
  have hi := e.inside
  obtain ⟨_,ht,p⟩ := SATRegisterWrite.clear x a b i j.val (by omega) (by have := j.isLt; omega)
  obtain ⟨_,hu,q⟩ := h j i g e
  obtain ⟨_,hv,r⟩ := SATRegisterWrite.write_rank x a b i hi
  rw [SATRankIndex.index x i g e.enabled j e.key] at r
  exact ⟨_,by unfold freeCost; omega,pass p (BooleanLink.call (fun y _ => y) q r)⟩

def step := follow locate (follow M.2 bump)
def price (n c : Nat) := cost n+c+3*n+17

theorem visit (h : Visits x a b M f C) (j : Index x) :
    ∃ t, t+2 ≤ price B C ∧ ∃ l : Int, -3 ≤ l ∧ l < B ∧
      (f j = false → l ≠ -3) ∧ (f j = true → l = -3) ∧
      Call (step M) (-3) (T j.val) t (f j) l (T (j.val+(f j).toNat)) := by
  obtain ⟨_,ht,i,g,e,p⟩ := found x a b j
  obtain ⟨_,hu,q⟩ := h j i g e
  have hi := e.inside
  cases v : f j <;> rw [v] at q
  · exact ⟨_,by unfold price; omega,i,by omega,by omega,by simp,by simp,pass p (fail bump q)⟩
  · have := capacity x
    obtain ⟨_,hv,r⟩ := increment x a b i j.val hi (by have := j.isLt; omega)
    exact ⟨_,by unfold price; omega,-3,by omega,by omega,by simp,by simp,pass p (pass q r)⟩

end ATL.Complexity.SATRegisterVisit
