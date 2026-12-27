import ATL.Complexity.ImplicitAction
import ATL.Complexity.ATSCheckedCases

/-! Separate total syntax recognition from access on successfully
decoded one-step packets. The structured index is proof-only.
No additional track is initialized from its fields. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding Guarded ATSPromise ATSRetained.Family

structure Request where
  packet : Packet
  game : Guarded.Input
  mask : Vector Bool game.players.val
  target : Fin game.atoms.val
  decoded : Wire.decode packet.word = some (Wire.step game mask target)

def valid (p : Packet) := ∃ r : Request, r.packet = p
def bank := pull ctx Request.packet
def row (r : Request) := r.game.rows r.game.start
def coalition (r : Request) (i : Fin r.game.players.val) := r.mask[i.val]
def region (r : Request) (t : Fin r.game.states.val) := (r.game.rows t).labels[r.target.val]
def actions (r : Request) := values (merge (coalition r)
  (profile (row r).menus r.packet.left) (profile (row r).menus r.packet.right))
def answer (r : Request) := region r (choose (actions r) (row r).program.fallback (row r).program.rules)

theorem agreed (r : Request) :
    accepts r.packet.word r.packet.left r.packet.right ↔ answer r = true := by
  constructor
  · rintro ⟨x,e,c,a,h,g⟩
    rw [r.decoded] at e
    cases e
    cases h
    rw [result] at g
    exact g
  · intro h
    refine ⟨_,r.decoded,r.mask,r.target,rfl,?_⟩
    rw [result]
    exact h

theorem shaped (p : Packet) (h : accepts p.word p.left p.right) : valid p := by
  obtain ⟨⟨s,f⟩,e,c,a,t,_⟩ := h
  change f = _ at t
  change Vector Bool s.players.val at c
  change Fin s.atoms.val at a
  rw [t] at e
  exact ⟨⟨p,s,c,a,e⟩,rfl⟩

theorem split (a : Test ctx valid) (b : Bit bank answer) : Physical := by
  classical
  let f : Subtype valid → Request := fun p => Classical.choose p.property
  have e (p) : (f p).packet = p.val := Classical.choose_spec p.property
  have v : Bit (restrict ctx valid) (fun p => answer (f p)) := by
    obtain ⟨Q,K,lq,lk,P,l,o,d,g⟩ := b
    refine ⟨Q,K,lq,lk,P,l,o,d,fun p => ?_⟩
    have t := g (f p)
    simp only [bank,pull,e] at t
    exact t
  have n : Num ctx ctx.size := size (input ctx (some ()))
  apply (guarded n a (q:=fun p => accepts p.word p.left p.right) ((Test.bit v).iff ?_)).iff
  · intro p
    exact ⟨And.right,fun h => ⟨shaped p h,h⟩⟩
  · intro p
    have t := agreed (f p)
    rw [e] at t
    exact t.symm

end ATL.Complexity.Implicit.Upper
