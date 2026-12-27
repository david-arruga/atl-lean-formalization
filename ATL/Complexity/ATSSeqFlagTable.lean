import ATL.Complexity.ATSSeqFlagMenus

/-! All rows of the listed sequential instance, in the order used by
the physical printer. Neither history nor witness bits are supplied. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT ATSFlagScan
variable {X : Type} {C : Context X} {m n p : X → Nat}
  {g : (x : X) → Instance (m x) (n x) (p x)} {s : Point n p}

theorem locals (a : Ready C g) (u : Named C s) :
    Emit C (fun x => (both (m x) (p x)).flatMap fun i =>
      true :: ATSFlagScan.menu (Seq.moves (g x) (s x) (some i))) := by
  simp only [both,List.flatMap_append,List.flatMap_map]
  apply append
  · exact enumerate a.vars (f:=fun x i =>
      true :: ATSFlagScan.menu (Seq.moves (g x) (s x) (some (.inl i))))
      (tag (variableMenu (a.up a.vars) (u.move (up a.vars)) (i:=fun t => .inl t.2)
        (index a.vars)))
  · exact enumerate a.period (f:=fun x i =>
      true :: ATSFlagScan.menu (Seq.moves (g x) (s x) (some (.inr i))))
      (tag (variableMenu (a.up a.period) (u.move (up a.period)) (i:=fun t => .inr t.2)
        (plus (a.up a.period).vars (index a.period))))

theorem line (a : Ready C g) (u : Named C s) :
    Emit C (fun x => row (Seq.line (g x) (s x))) := by
  simp only [ATSFlagScan.row,Seq.line,players,List.map_cons,List.map_map,pack_cons]
  apply append (frame (append (labelBit a u 0) (labelBit a u 1)))
  apply tag
  apply append (challengerMenu a u)
  simp only [pack,List.flatMap_map]
  exact append (locals a u) (fixed _ [false])

theorem allRows (a : Ready C g) :
    Emit C (fun x => ATSFlagScan.bits (sequential (g x))) := by
  simp only [ATSFlagScan.bits,sequential,pack,List.flatMap_map]
  apply append _ (fixed C [false])
  apply traverse a.period a.count (f:=fun x s => true :: row (Seq.line (g x) s))
  intro Y D ρ e t b
  exact tag (line (a.move e) b)

end ATL.Complexity.ATSRetained.Family.Level
