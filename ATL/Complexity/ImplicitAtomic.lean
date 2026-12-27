import ATL.Complexity.ImplicitSplit

/-! Exact recognition of the entire one-step suffix. Reconstruct
the coalition from the received mask, then check the candidate atom
code and require the end of the word. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding ATSPromise ATSRetained.Family

def maskBits (k : Nat) (w : Word) := (w.drop 3).take k
def atomic (k p : Nat) (w : Word) :=
  ∃ (c : Vector Bool k) (a : Fin p), w = putTree (.next c (.atom a)) []

theorem match_iff (k p : Nat) (w : Word) :
    atomic k p w ↔ (maskBits k w).length = k ∧
      ∃ a : Fin p, w = [false,true,true] ++ (maskBits k w ++ ([false,false,false] ++ putIndex a [])) := by
  constructor
  · rintro ⟨c,a,rfl⟩
    have e : maskBits k (putTree (.next c (.atom a)) []) = c.toList := by
      simp [maskBits,putTree]
    rw [e]
    exact ⟨Vector.length_toList,a,rfl⟩
  · rintro ⟨h,a,e⟩
    refine ⟨⟨(maskBits k w).toArray,by simpa⟩,a,?_⟩
    simpa [putTree] using e

theorem atomic_test {X : Type} {C : Context X} {k p : X → Nat} {w : X → Word}
    (a : Num C k) (b : Num C p) (e : Emit C w) :
    Test C (fun x => atomic (k x) (p x) (w x)) := by
  have t := ATSCell.take a (ATSCell.cut (constant C 3) e)
  simp only [match_iff]
  apply Test.both
  · exact (Test.bit (equal (size t) a)).iff (by intro x; exact beq_iff_eq)
  · apply Test.someIndex b
    have d := Address.emit (C:=extend b) (n:=fun y => p y.1) (i:=fun y => y.2)
      (lift b b) (index b)
    exact Guess.eqTest (lift b e) (append (fixed _ [false,true,true])
      (append (lift b t) (append (fixed _ [false,false,false]) d)))

theorem frame_iff (p : Packet) :
    valid p ↔ ∃ x w, (Wire.frame.run p.word).1 = some (x,w) ∧
      atomic x.players.val x.atoms.val w := by
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨r.game,putTree (.next r.mask (.atom r.target)) [],?_,r.mask,r.target,rfl⟩
    exact (Wire.frame.exactRead ..).mpr ((Wire.decode_iff ..).mp r.decoded)
  · rintro ⟨x,w,e,c,a,rfl⟩
    exact ⟨⟨p,x,c,a,(Wire.decode_iff ..).mpr ((Wire.frame.exactRead ..).mp e)⟩,rfl⟩

end ATL.Complexity.Implicit.Upper
