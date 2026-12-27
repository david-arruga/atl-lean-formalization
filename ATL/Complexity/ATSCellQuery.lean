import ATL.Complexity.ATSCellEquations

/-! Discharge an individual query against any exact predecessor
service. Only the addressed mask, target layer and row matter. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSPromise
variable {s : Source} {w h u v : Word} {j : Nat} {i : Fin s.states.val}

def Can (s : Source) (p : Word → Prop) := ∃ z : Word, z.length = base (wire s) ∧ p z

theorem fixed (s : Source) (p : Prop) : Can s (fun _ => p) ↔ p :=
  ⟨fun ⟨_,_,a⟩ => a,fun a => ⟨List.replicate _ false,List.length_replicate,a⟩⟩

theorem keep (s : Source) (p : Prop) (q : Word → Prop) :
    Can s (fun z => p ∧ q z) ↔ p ∧ Can s q := by
  constructor
  · rintro ⟨z,l,a,b⟩; exact ⟨a,z,l,b⟩
  · rintro ⟨a,z,l,b⟩; exact ⟨z,l,a,b⟩

theorem exitOr (s : Source) (p : Prop) (q : Word → Prop) :
    Can s (fun z => p ∨ q z) ↔ p ∨ Can s q := by
  constructor
  · rintro ⟨z,l,a|b⟩
    · exact .inl a
    · exact .inr ⟨z,l,b⟩
  · rintro (a|⟨z,l,b⟩)
    · exact ⟨List.replicate _ false,List.length_replicate,.inl a⟩
    · exact ⟨z,l,.inr b⟩

theorem team_eq (c : ATSOracle.Team s) (r : Word) :
    team s.players.val (c.toList ++ r) = fun a => c[a.val] := by
  funext a
  unfold team bit
  rw [List.getElem?_append_left (by simp)]
  simp

theorem answer {ok : s.Valid} {ask : ATSOracle.Ask s} (e : ATSOracle.Exact s ok ask)
    (c : ATSOracle.Team s) (r : Word) (i : Fin s.states.val)
    {t : ATSOracle.Region s} (a : Stored s h w j t) :
    Can s (fun z => query s h (c.toList ++ r) z i w.length j) ↔ ask c t i = true := by
  have g : region s.states.val (rad s) w.length j h = fun x => t[x.val] := funext a
  unfold Can query
  rw [team_eq,g,predecessor s ok,e]
  rfl

theorem Before.read {t : ATSOracle.Region s} (b : Before s h u w j i)
    (l : v.length < w.length) (g : Stored s h v (width s) t) :
    child s u v i ↔ t[i.val] = true := by
  change bit u (addr s v (width s) i) = true ↔ _
  rw [b.child_eq l g i]

theorem before {t : ATSOracle.Region s} (b : Before s h u w j i)
    (l : v.length < w.length) (g : Stored s h v (width s) t) :
    Stored s u v (width s) t := b.child_eq l g

end ATL.Complexity.ATSCell
