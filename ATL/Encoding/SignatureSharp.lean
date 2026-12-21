import ATL.Encoding.SignatureBoundary

namespace ATL.Encoding.Listed.Signature

open Forward.Bare
variable {p : Block.Positive}

theorem universal {A S T : Type} (G : ATL.Game A S) (H : ATL.Game A T) :
    G.MatchesMoves H (fun _ _ => True) := by
  intro s t _ C m
  obtain ⟨u,h⟩ := G.moveOutcome_nonempty C s m
  exact ⟨fun a _ => Classical.choice (H.actionNonempty t a),fun _ _ => ⟨u,h,trivial⟩⟩

def raw (p : Block.Positive) (w : Word) : Vector Bool p.val :=
  if h : w.length = p.val then ⟨w.toArray,by simpa using h⟩ else Vector.replicate _ false

/-- A single state suffices for all uniform-label models here. -/
def compact (p : Block.Positive) : Decoder p where
  State _ := Fin 1
  model w := (attach (game one p (raw p w))).game.toModel
  point _ := 0

theorem raw_exact (v : Vector Bool p.val) : raw p v.toList = v := by
  simp [raw,Vector.toList]

theorem uniform {S : Type} (s : S) (M : Model (Fin 1) S (Fin p.val)) (v : Vector Bool p.val)
    (h : ∀ t (i : Fin p.val), M.label t i ↔ v[i.val] = true) :
    Covers M (compact p) v.toList := by
  refine ⟨fun _ _ => True,⟨?_,universal ..,universal ..⟩,s,trivial⟩
  intro t u _ i
  change M.label t i ↔ (raw p v.toList)[i.val] = true
  rw [raw_exact]
  exact h t i

theorem sharp (q : Block.Positive) (v : Vector Bool p.val) :
    v.toList.length = p.val ∧
    Covers (attach (game q p v)).game.toModel (compact p) v.toList ∧
    Covers ((listed q p v).system (legal q p v)).toModel (compact p) v.toList := by
  exact ⟨by simp,uniform ⟨0,q.property⟩ _ v (fun _ _ => Iff.rfl),
    uniform ⟨0,q.property⟩ _ v (fun _ _ => Iff.rfl)⟩

end ATL.Encoding.Listed.Signature
