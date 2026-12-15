import ATL.Encoding.TreeScan

/-! Validate the complete binary instance before constructing either the
game or the formula. Checked on malformed words as well as encoder outputs. -/
namespace ATL.Encoding.GameScan
open Block Skip

def scan (w : Word) : Option Bool := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let d ← dropValue (index q.val) c
  let e ← many (RowScan.row k.val p.val q.val) q.val d
  some (TreeScan.valid k.val p.val e)

def valid (w : Word) := scan w == some true

theorem valid_iff (w : Word) :
    valid w = true ↔ ∃ x, w = encodeGame x := by
  simp only [valid,beq_iff_eq,scan,bind,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨⟨k,a⟩,hk,⟨p,b⟩,hp,⟨q,c⟩,hq,d,hd,e,he,h⟩
    dsimp only at hp hq
    obtain ⟨s,hs⟩ := (drop_exact (index q.val) c d).mp hd
    obtain ⟨rows,hr⟩ := (RowScan.rows k.val p.val q.val d e).mp he
    obtain ⟨f,hf⟩ := (TreeScan.valid_iff k.val p.val e).mp h
    refine ⟨⟨k,p,q,s,rows,f⟩,?_⟩
    rw [(positive.exactRead ..).mp hk,(positive.exactRead ..).mp hp,
      (positive.exactRead ..).mp hq,hs,hr,hf]
    rfl
  · rintro ⟨⟨k,p,q,s,rows,f⟩,rfl⟩
    refine ⟨(k,_),roundTrip ..,(p,_),roundTrip ..,(q,_),roundTrip ..,_,
      (drop_exact (index q.val) ..).mpr ⟨s,rfl⟩,_,
      (RowScan.rows k.val p.val q.val ..).mpr ⟨rows,rfl⟩,?_⟩
    exact (TreeScan.valid_iff ..).mpr ⟨f,rfl⟩

theorem agrees (w : Word) : valid w = (decodeGame w).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [valid_iff,Option.isSome_iff_exists,decodeGame_iff]

theorem bounded {w : Word} (h : valid w = true) :
    ∃ x, decodeGame w = some x ∧ GameBounds.Fits x w.length := by
  obtain ⟨x,hx⟩ := (valid_iff w).mp h
  have eq := (decodeGame_iff w x).mpr hx
  exact ⟨x,eq,GameBounds.decoded eq⟩

def guarded (w : Word) := if valid w then modelCheck w else false

theorem guarded_eq (w : Word) : guarded w = modelCheck w := by
  rw [guarded,agrees,modelCheck]
  cases decodeGame w <;> rfl

end ATL.Encoding.GameScan
