import ATL.Complexity.AppendCursor

/-! Compact writes move the output frontier by one for every field.
The terminal flag, not the truth bit, determines continuation. -/
namespace ATL.Complexity.AppendHit
open Encoding FieldCell FieldBoundary FieldDirectory HitPrefix DecisionLink TickPath AppendCursor

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (bs : Word) (b : Bool)

theorem write (room : slot d bs < p) (le : p ≤ finish d) :
    Path (machine b) ⟨2,slot d bs,pin d s p bs⟩ 1
      ⟨3,slot d bs+1,pin d s p (bs ++ [b])⟩ := by
  apply FieldLift.write (m := .right) rfl
  · rw [view _ _ _ _ _ (by omega),view _ _ _ _ _ (by omega),update _ _ _ (by omega)]
    simp +decide [machine,unpack,vacant d bs (by omega),writeBit]
  · intro j ne
    simp only [pin,swap,tape,FieldBoundary.set,elsewhere d bs b j ne]

theorem release (raw : (save (s p)).elim .blank Symbol.input = s p) :
    Path (machine b) ⟨3,p,pin d s p bs⟩ 1
      ⟨done (tag d p == .more),p,tape (layer d bs) s⟩ := by
  have cmd : (machine b).transition 3 (pin d s p bs p) =
      ⟨done (tag d p == .more),tape (layer d bs) s p,.stay⟩ := by
    have e : restore (pin d s p bs p) = tape (layer d bs) s p := undo _ _ _ _ rfl raw
    have h : (read (pin d s p bs p)).2 = AtomRegister.fence := by
      simp [pin,swap,tape,RegionTape.write,unpack]
    have a : (read (pin d s p bs p)).1.tag = tag d p := by
      simp [pin,swap,tape,FieldBoundary.set,unpack,layer]
    simp +decide [machine,h,e,a]
  simpa [Motion.offset] using FieldLift.write rfl cmd (fun j ne => (view d s p bs j ne).symm)

theorem call (room : slot d bs < p) (le : p ≤ finish d) (raw : (save (s p)).elim .blank Symbol.input = s p)
    (free : ∀ i, slot d bs < i → i < p → s i ≠ AtomRegister.fence) :
    Call (machine b) p (tape (layer d bs) s) (2*(p-d.start).toNat+2)
      (tag d p == .more) p (tape (layer d (bs ++ [b])) s) := by
  have a := seek d s p bs b room
  have g := write d s p bs b room le
  have z : Path (machine b) ⟨3,slot d bs+1,pin d s p (bs ++ [b])⟩
      (p-(slot d bs+1)).toNat ⟨3,p,pin d s p (bs ++ [b])⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro i l u
    rw [view _ _ _ _ _ (by omega)]
    simp +decide [machine,unpack,free i (by omega) u]
  have h := join (join (join a g) z) (release d s p (bs ++ [b]) b raw)
  rw [show (p-d.start).toNat+1+bs.length+1+(p-(slot d bs+1)).toNat+1 =
    2*(p-d.start).toNat+2 by unfold slot at *; omega] at h
  exact ⟨_,h,by cases tag d p <;> rfl⟩

end ATL.Complexity.AppendHit
