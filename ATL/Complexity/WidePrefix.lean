import ATL.Complexity.WideRow
import ATL.Complexity.DirectoryPrefix

/-! First halt through row zero, with no bound on the number of
states. The remaining rows and query are not inspected for validity. -/
namespace ATL.Complexity.WidePrefix
open Encoding Block DecisionSeq TapeReader

abbrev machine := follow (AlphabetLift.extend 5 GamePrefix.machine) WideRow.machine

def parse (w : Word) : Option Word := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (_,u) ← readIndex q.val c
  RowScan.row k.val p.val q.val u

theorem bad {w : Word} (h : GamePrefix.parse w = none) : parse w = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r e
  change parse w = some r at e
  simp only [parse,bind,Option.bind_eq_some_iff] at e
  obtain ⟨x,a,y,b,z,c,u,d,_⟩ := e
  have ok : GamePrefix.parse w = some u.2 := by
    simp only [GamePrefix.parse,bind,Option.bind_eq_some_iff]
    exact ⟨x,a,y,b,z,c,u,d,rfl⟩
  rw [h] at ok
  contradiction

theorem on_prefix (k p q : Positive) (s : Fin q.val) (w : Word) :
    parse (GamePrefix.word k p q s w) = RowScan.row k.val p.val q.val w := by
  simp [parse,GamePrefix.word,GameHeaders.bits,roundTrip,readIndex_putIndex]

theorem reads (w : Word) :
    Reads machine w 0 (parse w) (56*(w.length+5)^4) := by
  have le : 16*(w.length+2)^2+40*(w.length+5)^4 ≤ 56*(w.length+5)^4 := by
    have x := Nat.le_trans (Nat.pow_le_pow_left (show w.length+2 ≤ w.length+5 by omega) 2)
      (Nat.pow_le_pow_right (by omega) (show 2 ≤ 4 by decide))
    omega
  apply mono _ le
  cases h : GamePrefix.parse w with
  | none =>
    rw [bad h]
    obtain ⟨t,l,j,v,p⟩ := GamePrefix.failure w h
    have x := AlphabetLift.call 5 p
    rw [AlphabetLift.initial] at x
    exact ⟨t,Nat.le_trans (Nat.le_trans l (RowHandoff.quadratic _))
      (Nat.le_add_right ..),_,_,fail _ x⟩
  | some r =>
    obtain ⟨k,p,q,s,rfl⟩ := (GamePrefix.exact_parse ..).mp h
    rw [on_prefix]
    apply chain (N := WideRow.machine) (f := RowScan.row k.val p.val q.val)
      (WideRow.lift (DirectoryPrefix.initial_read k p q s r))
    intro t e
    cases e
    have eq : GamePrefix.word k p q s r = (FieldGap.headers k p q ++ putIndex s []) ++ r := by
      rw [GamePrefix.word,FieldGap.split,List.append_assoc,← putIndex_append,List.nil_append]
    rw [eq,List.length_append,Nat.add_sub_cancel]
    simpa only [List.length_append] using WideRow.reads k p q (putIndex s []) r

theorem complete (w : Word) :
    ∃ t ≤ 56*(w.length+5)^4, machine.FirstHalt w t (parse w).isSome ∧
      ∀ r, parse w = some r →
        (machine.run w t).head + (r.length : Int) = w.length ∧
        (machine.run w t).tape = Machine.initialTape w :=
  first_halt (reads w)

end ATL.Complexity.WidePrefix
