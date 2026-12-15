import ATL.Complexity.QueryHandoff
import ATL.Complexity.QueryReader

/-! A decision machine for the canonical image of encodeGame.
A valid word can still have a false query at the designated state. -/
namespace ATL.Complexity.WordValidator
open Encoding Block DecisionSeq DecisionLink QueryHandoff

abbrev machine := follow GameData.machine QueryReader.machine

def time (n : Nat) := 111*(n+5)^6

theorem budget (n : Nat) : 66*(n+5)^6 + QueryReader.cost n ≤ time n := by
  have x : (n+5)^5 ≤ (n+5)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have := QueryReader.bound n
  unfold time
  omega

theorem tail (k p q : Positive) (s : Fin q.val)
    (rows : Fin q.val → GameRow k.val p.val q.val) (r : Word) :
    let w := block k p q s rows r
    ∃ t ≤ QueryReader.cost w.length, ∃ l v,
      Call QueryReader.machine (w.length-r.length : Nat) (Machine.initialTape w)
        t (GameScan.valid w) l v ∧
        (GameScan.valid w = true → l = 0 ∧ v = Machine.initialTape w) := by
  let g := positive.bits q ++ (putIndex s [] ++
    ((rowBlock k.val p.val q.val).seq q.val).bits rows)
  have e : block k p q s rows r = QueryReader.lead k p g ++ r := by
    simp [block,GamePrefix.word,GameHeaders.bits,QueryReader.lead,g,← putIndex_append]
  dsimp only
  rw [valid,e,List.length_append,Nat.add_sub_cancel]
  simpa only [List.length_append] using QueryReader.reads k p g r

theorem call (w : Word) :
    ∃ t ≤ time w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (GameScan.valid w) l v ∧
        (GameScan.valid w = true → l = 0 ∧ v = Machine.initialTape w) := by
  have first := GameData.reads w
  cases h : GameData.parse w with
  | none =>
    rw [h] at first
    obtain ⟨t,le,l,v,x⟩ := first
    rw [(reject h).1]
    exact ⟨t,Nat.le_trans (Nat.le_trans le (Nat.le_add_right ..)) (budget _),l,v,fail _ x,by simp⟩
  | some r =>
    rw [h] at first
    obtain ⟨_,_,t,le,x⟩ := first
    obtain ⟨k,p,q,s,rows,rfl⟩ := (exact_parse ..).mp h
    obtain ⟨j,l,a,v,y,post⟩ := tail k p q s rows r
    exact ⟨_,Nat.le_trans (Nat.add_le_add le l) (budget _),a,v,pass x y,post⟩

theorem complete (w : Word) :
    ∃ t ≤ time w.length, machine.FirstHalt w t (GameScan.valid w) ∧
      (GameScan.valid w = true →
        (machine.run w t).head = 0 ∧ (machine.run w t).tape = Machine.initialTape w) := by
  obtain ⟨t,le,i,v,x,post⟩ := call w
  obtain ⟨h,a,b⟩ := initial x
  exact ⟨t,le,h,fun e => ⟨a.trans (post e).1,b.trans (post e).2⟩⟩

def canonical (w : Word) := ∃ x, w = encodeGame x

theorem decides : machine.DecidesWithin canonical time := by
  intro w
  obtain ⟨t,le,h,_⟩ := complete w
  exact ⟨t,le,_,h,GameScan.valid_iff w⟩

theorem polynomial (n : Nat) : time n ≤ (111*3^6)*(n+2)^6 := by
  unfold time
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem inP : InP canonical :=
  InP.of_bound ⟨_,_,_,decides⟩ _ _ polynomial

end ATL.Complexity.WordValidator
