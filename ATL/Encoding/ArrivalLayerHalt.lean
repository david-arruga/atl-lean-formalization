import ATL.Encoding.ArrivalLayerBound

/-! No early halt. The last layer becomes the cache exactly one
transition before the generator detects the empty menu stack. -/
namespace ATL.Encoding.Listed.Forward.Layer
variable {k : Nat}

theorem first (d : Menus k) (t : Nat) :
    prog.final (Local.run prog t (boot (MenuControl.input d))).pc = true ↔ time d ≤ t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro late
    have le : t ≤ (MenuControl.input d).length+1 + duration d := by unfold time at late; omega
    let x := boot (MenuControl.input d)
    have r := Local.extend prog (show Local.run prog t x = Local.run prog t x from rfl) h le
    have f : Local.run prog ((MenuControl.input d).length+1) x =
        st .next (MenuControl.push (MenuControl.input d) []) [] [false] [] 0 0 0 := flip _ _
    rw [Local.add _ (_+1),f,MenuControl.push,product _ _ (by simp)] at r
    change prog.final (Local.run prog t x).pc = true at h
    rw [← r] at h
    contradiction
  · intro le
    rw [Local.extend _ (generated d) rfl le]
    rfl

theorem physical (d : Menus k) :
    Local.after prog (2*time d) (Local.install (boot (MenuControl.input d))) =
      Local.install (done (ActionBits.store d)) := by
  rw [Local.simulation,generated]

end ATL.Encoding.Listed.Forward.Layer
