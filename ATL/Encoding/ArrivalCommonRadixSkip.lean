import ATL.Encoding.ArrivalCommonRadixAdvance

/-! The projected program crosses exactly the table following the
headers. A suffix of arbitrary bits cannot be mistaken for another row. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Advance
open Stack

def boot (c : Context) (m : Word) (k b d : Nat) :=
  project c (Census.st (.menu .player) m [] 0 0 0 k d 0 1 0 0 b)

def result (c : Context) (m : Word) (k b d : Nat) :=
  project c (Census.boundary m [] 0 0 0 k d b)

variable {k p q : Nat} (c : Context) (f : Menus k) (b d : Nat)

def steps := (Feed.menuTime f 1 + ((k+1)+1)) + (entries f*(2*d+3)+1)

theorem complete (w u : Word) (len : w.length = entries f*d) :
    let z := boot c (Source.headers (Setup.radices f) ++ (w ++ u)) k b d
    Local.run prog (steps f d) z = result c u k (b+entries f) d ∧
    ∀ j, prog.final (Local.run prog j z).pc = true ↔ steps f d ≤ j := by
  let m := MenuControl.input f
  let s := Census.st (.menu .player) (m ++ (w ++ u)) [] 0 0 0 k d 0 1 0 0 b
  have e : Local.run Census.prog (steps f d) s =
      Census.boundary u (MenuControl.push w (MenuControl.push m [])) 0 0 0 k d (b+entries f) := by
    unfold steps s m
    rw [Local.add,Census.menus,Census.destinations _ _ _ _ _ _ _ _ _ _ len]
  have g := untilNext c (steps f d) s ⟨True.intro,rfl⟩ (by rw [e]; rfl)
  rw [e] at g
  rw [← Source.heads]
  exact g

theorem physical (r : GameRow k p q) (u : Word) :
    let z := Local.install (boot c ((r.bits ++ u).drop p) k b (indexWidth q))
    let t := 2*steps r.menus (indexWidth q)
    Local.after prog t z = Local.install (result c u k (b+entries r.menus) (indexWidth q)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have g := Local.physical prog (complete c r.menus b (indexWidth q)
    ((tableBlock q r.menus).bits r.next) u (tableBlock_length r.menus r.next))
  rw [GameRow.bits,Source.heads,List.append_assoc,List.append_assoc]
  have e : ∀ v : Word, (r.labels.toList ++ v).drop p = v := by
    intro v
    simpa only [Vector.length_toList] using List.drop_left (l₁ := r.labels.toList) (l₂ := v)
  rw [e]
  exact g

end ATL.Encoding.Listed.Forward.Common.Restricted.Advance
