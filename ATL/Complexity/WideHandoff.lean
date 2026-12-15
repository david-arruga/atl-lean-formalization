import ATL.Complexity.WidePrefix
import ATL.Complexity.TableHandoff

/-! A complete first row is necessary for acceptance of the game.
Further rows, formula validation and evaluation remain separate. -/
namespace ATL.Complexity.WideHandoff
open Encoding Block WidePrefix

def remaining (x : GameInput) :=
  ((List.finRange x.states.val).drop 1).flatMap (fun i => (x.rows i).bits) ++ putTree x.formula []

theorem exact_parse (w r : Word) :
    parse w = some r ↔ ∃ (k p q : Positive) (s : Fin q.val) (y : GameRow k.val p.val q.val),
      w = GamePrefix.word k p q s (y.bits ++ r) := by
  constructor
  · intro h
    cases e : GamePrefix.parse w with
    | none => rw [bad e] at h; contradiction
    | some t =>
      obtain ⟨k,p,q,s,rfl⟩ := (GamePrefix.exact_parse ..).mp e
      rw [on_prefix] at h
      obtain ⟨y,rfl⟩ := (RowScan.exact_row ..).mp h
      exact ⟨k,p,q,s,y,rfl⟩
  · rintro ⟨k,p,q,s,y,rfl⟩
    rw [on_prefix]
    exact (RowScan.exact_row ..).mpr ⟨y,rfl⟩

theorem encoded (x : GameInput) : parse (encodeGame x) = some (remaining x) := by
  apply (exact_parse ..).mpr
  refine ⟨x.players,x.atoms,x.states,x.start,x.rows (TableHandoff.first x),?_⟩
  have e : List.finRange x.states.val =
      TableHandoff.first x :: (List.finRange x.states.val).drop 1 := by
    have t := List.drop_eq_getElem_cons (l := List.finRange x.states.val) (i := 0)
      (by simp [x.states.property])
    rw [List.drop_zero,List.getElem_finRange] at t
    exact t
  rw [encodeGame,seq_bits,e,List.flatMap_cons]
  simp only [remaining,GamePrefix.word,GameHeaders.bits,rowBlock,index,
    List.append_assoc,← putIndex_append,List.nil_append]

theorem reject {w : Word} (h : parse w = none) : modelCheck w = false := by
  cases e : modelCheck w with
  | false => rfl
  | true =>
    obtain ⟨x,rfl,_⟩ := (modelCheck_iff w).mp e
    rw [encoded] at h
    contradiction

end ATL.Complexity.WideHandoff
