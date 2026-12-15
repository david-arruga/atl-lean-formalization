import ATL.Complexity.GameData

/-! A query is the exact remainder after the canonical rows. A
well-formed game block alone does not ensure a well-formed query. -/
namespace ATL.Complexity.QueryHandoff
open Encoding Block Skip GameData

def block (k p q : Positive) (s : Fin q.val)
    (rows : Fin q.val → GameRow k.val p.val q.val) (r : Word) :=
  GamePrefix.word k p q s (((rowBlock k.val p.val q.val).seq q.val).bits rows ++ r)

theorem exact_parse (w r : Word) :
    parse w = some r ↔ ∃ k p q s rows, w = block k p q s rows r := by
  constructor
  · intro h
    cases e : GamePrefix.parse w with
    | none => rw [bad e] at h; contradiction
    | some t =>
      obtain ⟨k,p,q,s,rfl⟩ := (GamePrefix.exact_parse ..).mp e
      rw [on_prefix] at h
      obtain ⟨rows,rfl⟩ := (RowScan.rows ..).mp h
      exact ⟨k,p,q,s,rows,rfl⟩
  · rintro ⟨k,p,q,s,rows,rfl⟩
    rw [block,on_prefix]
    exact (RowScan.rows ..).mpr ⟨rows,rfl⟩

theorem encoded (x : GameInput) : parse (encodeGame x) = some (putTree x.formula []) := by
  apply (exact_parse ..).mpr
  exact ⟨x.players,x.atoms,x.states,x.start,x.rows,by
    simp [block,GamePrefix.word,GameHeaders.bits,encodeGame,index,← putIndex_append]⟩

theorem reject {w : Word} (h : parse w = none) : GameScan.valid w = false ∧ modelCheck w = false := by
  have inv : decodeGame w = none := by
    apply (decodeGame_none_iff w).mpr
    rintro ⟨x,rfl⟩
    rw [encoded] at h
    contradiction
  simp [GameScan.agrees,modelCheck,inv]

theorem valid (k p q : Positive) (s : Fin q.val) (rows : Fin q.val → GameRow k.val p.val q.val)
    (r : Word) :
    GameScan.valid (block k p q s rows r) = TreeScan.valid k.val p.val r := by
  have ok := (RowScan.rows k.val p.val q.val
    (((rowBlock k.val p.val q.val).seq q.val).bits rows ++ r) r).mpr ⟨rows,rfl⟩
  simp [GameScan.valid,GameScan.scan,block,GamePrefix.word,GameHeaders.bits,roundTrip,
    dropValue,index,readIndex_putIndex,ok]

end ATL.Complexity.QueryHandoff
