import ATL.Complexity.TemporalCPU

/-! Composition from endpoint banks and live child storage to an
updated stack. Both index passes and every notification are included. -/
namespace ATL.Complexity.TemporalPath
open WordISA WordPath IndexMemory TemporalPorts
variable (a : Args) (m : Mem) (player : Bool) {B : Nat}
open PathEmbedding TemporalCPU
variable (g : IndexBuild.Store) (w : PendingStack.Work)
  (t : Fin a.q → Bool) (es : WorklistMap.Edges a.n)
local notation "M" => TemporalCPU.machine a m player g w

def mark (cap : a.q ≤ a.n) (i : Fin a.q) :=
  WorkFinish.marks a player t es ⟨i.val,Nat.lt_of_lt_of_le i.isLt cap⟩

theorem path (h : Valid a m player B)
    (bits : ∀ i : Fin a.q, m.bits (base a m player+i.val) = (t i).toNat)
    (len : es.length = a.e) (input : EndpointBanks.Holds m.input es) :
    ∃ d ≤ fuel a, ∃ z, Path M B (start m) d z ∧ (M).halt z = true ∧
      output a player z = RegionStack.push (TemporalStore.lower a m player) a.row
        (fun i => flip player (mark a player t es h.cap i)) := by
  let f := regs a m player
  let u := args a f
  have o := one a m player h
  have ready : WorkCode.Ready u m.bits t B :=
    ⟨o,h.cap,Nat.le_trans (child a m player h) (by have := h.space; omega),bits⟩
  obtain ⟨n,l,p⟩ := TemporalPorts.entry a m player h
  obtain ⟨k,b,r,layout,q⟩ := DualLayout.path a m.input g es len input o h.room
  obtain ⟨j,c,file,s,e,v⟩ := WorkFinish.path u r m.bits player t w es len layout h.room ready
  let y := {m with tmp := s.seen}
  have ok : TemporalCopy.Matches a y (mark a player t es h.cap) :=
    fun i => v ⟨i.val,Nat.lt_of_lt_of_le i.isLt h.cap⟩
  have valid : Valid a y player B := ⟨h.live,h.depth,h.row,h.cap,h.room,h.ref,h.space⟩
  obtain ⟨z,post,stop,out⟩ := TemporalStore.path a y player valid _ ok
  have ep := liftPath (TemporalCPU.entry a m player g w) p
  have ix := liftPath (index a m player g w f) q
  have cnt := liftPath (counter a m player g w f) e
  have cp := liftPath (copy a m player g w) post
  refine ⟨n+(k+(j+(6*a.q+3+1)+1)+1),?_,.copy z,?_,stop,out⟩
  · have c' : j ≤ 17*(3*a.n+2*a.e+2)+1 := c
    unfold DualLayout.fuel at b
    unfold fuel
    omega
  · exact join ep (.step rfl (by intro l; contradiction)
      (join ix (.step rfl (by intro l; contradiction)
        (join cnt (.step rfl (by intro l; contradiction) cp)))))

end ATL.Complexity.TemporalPath
