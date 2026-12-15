import ATL.Complexity.HitPrefix

/-! The next field may be the following row or formula. Its symbol
serves as a reversible return marker. -/
namespace ATL.Complexity.AppendCursor
open Encoding FieldCell FieldBoundary FieldDirectory HitPrefix DecisionLink TickPath

def writeBit (b : Bool) (x : Big) : Big :=
  pack {(read x).1 with out := some b} (read x).2

def done (more : Bool) : Fin 6 := if more then 4 else 5

def machine (b : Bool) : Machine 6 864 where
  start := 0
  answer p := if p.val < 4 then none else some (p == 4)
  transition p x :=
    let (a,y) := read x
    match p.val with
    | 0 => ⟨1,FieldBoundary.replace AtomRegister.fence x,.left⟩
    | 1 => if a.tag == .first then ⟨2,x,.stay⟩ else ⟨1,x,.left⟩
    | 2 => if a.out.isSome then ⟨2,x,.right⟩ else ⟨3,writeBit b x,.right⟩
    | _ => if y == AtomRegister.fence then
        ⟨done (a.tag == .more),restore x,.stay⟩ else ⟨3,x,.right⟩

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (bs : Word) (b : Bool)
def pin := swap (layer d bs) s p AtomRegister.fence

theorem view (j : Int) (h : j ≠ p) :
    pin d s p bs j = pack (layer d bs j) (s j) :=
  outside _ _ _ _ _ h

theorem seek (room : slot d bs < p) :
    Path (machine b) ⟨0,p,tape (layer d bs) s⟩ ((p-d.start).toNat+1+bs.length)
      ⟨2,slot d bs,pin d s p bs⟩ := by
  have a : Path (machine b) ⟨0,p,tape (layer d bs) s⟩ 1 ⟨1,p-1,pin d s p bs⟩ := by
    apply FieldLift.write (m := .left) rfl
    · rw [pin,atSite]; rfl
    · exact outside _ _ _ _
  have lt : d.start < p := by unfold slot at room; omega
  have z : Path (machine b) ⟨1,p-1,pin d s p bs⟩ (p-1-d.start).toNat
      ⟨1,d.start,pin d s p bs⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro i l u
    rw [view _ _ _ _ _ (by omega)]
    have ne : (layer d bs i).tag ≠ .first := fun e => by
      have := (FieldDirectory.first d i).mp e; omega
    simp +decide [machine,unpack,ne]
  have g : Path (machine b) ⟨1,d.start,pin d s p bs⟩ 1
      ⟨2,d.start,pin d s p bs⟩ := by
    have e : (machine b).transition 1 (pin d s p bs d.start) = ⟨2,pin d s p bs d.start,.stay⟩ := by
      rw [view _ _ _ _ _ (by omega)]
      have h : (layer d bs d.start).tag = .first := (FieldDirectory.first ..).mpr rfl
      simp +decide [machine,unpack,h]
    exact InputCursor.unchanged rfl (show pin d s p bs d.start = _ from rfl) e
  have t : Path (machine b) ⟨2,d.start,pin d s p bs⟩ bs.length
      ⟨2,slot d bs,pin d s p bs⟩ := by
    apply FieldMotion.right _ _ rfl
    intro i l u
    rw [view _ _ _ _ _ (by unfold slot at room; omega)]
    simp +decide [machine,unpack,full d bs i l u]
  rw [show (p-d.start).toNat+1 = 1+(p-1-d.start).toNat+1 by omega]
  exact join (join (join a z) g) t

end ATL.Complexity.AppendCursor
