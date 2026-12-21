import ATL.Encoding.RelationRepeat

namespace ATL.Encoding.Listed.Relation.Reader
open ScanCost

variable (s : Loop) (i : Nat) (q B : Nat) (hq : 0 < q) (cap : q ≤ B)
include hq cap

def proposalCost (B : Nat) := (B+1)+(B*(2*B+3)+1)
def menuCost (B : Nat) := (B+1)+(B*(proposalCost B+1)+1)

theorem members (n m : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Trace (m*(2*B+3)) (atPC (.members s (ceiling q) i n m) w o)
      (manyTarget (Field.dest q) s.env.side (.members s (ceiling q) i n 0) o
        ((Field.dest q).readN m w).1) := by
  apply repeatRun (Field.dest q) s.env.side
    (fun j _ => .members s (ceiling q) i n j)
    (fun j _ => .index (.member s i n j) (ceiling q) [] []) B (2*B+2)
    (fun _ _ _ _ => rfl) _ m 0 w o hw
  intro j _ v l _
  have := width_le q hq
  exact Trace.more (indexRun (.member s i n j) l q hq v) (by omega)

theorem proposal (n : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (proposalCost B) (.proposal s (ceiling q) i n 0) w o s.env.side
      (Field.dest q).list (fun _ => .proposals s (ceiling q) i n) := by
  have a := unaryRun s.env.side (.proposal s (ceiling q) i n)
    (fun m => some (.members s (ceiling q) i n m))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) w o
  unfold Reads proposalCost
  apply Trace.join (a.more (Nat.succ_le_succ hw))
  rw [show ((Field.dest q).list.run w).1 =
    (readHeader w).bind (fun v => ((Field.dest q).readN v.1 v.2).1) from erase ..]
  cases e : readHeader w with
  | none => exact Trace.refl _ _
  | some v =>
    obtain ⟨m,r⟩ := v
    rw [(readHeader_iff ..).mp e,putHeader_length] at hw
    have h := members s i q B hq cap n m r (save s.env.side (putHeader m []) o) (by omega)
    apply Trace.join (h.more (Nat.mul_le_mul_right _ (show m ≤ B by omega)))
    rw [Option.bind_some]
    dsimp only
    cases t : ((Field.dest q).readN m r).1 with
    | none => exact Trace.refl _ _
    | some v =>
      obtain ⟨xs,u⟩ := v
      have len := ((Field.dest q).readN_iff ..).mp t
      simp only [manyTarget,target,Field.list,Field.count,len.1,save_append]
      exact Trace.one rfl

theorem proposals (n : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Trace (n*(proposalCost B+1)) (atPC (.proposals s (ceiling q) i n) w o)
      (manyTarget (Field.dest q).list s.env.side (.proposals s (ceiling q) i 0) o
        ((Field.dest q).list.readN n w).1) :=
  repeatRun (Field.dest q).list s.env.side
    (fun j _ => .proposals s (ceiling q) i j)
    (fun j _ => .proposal s (ceiling q) i j 0) B (proposalCost B)
    (fun _ _ _ _ => rfl) (fun j _ => proposal s i q B hq cap j) n 0 w o hw

theorem menu (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (menuCost B) (.menu s (ceiling q) i 0) w o s.env.side
      (Wire.menu q) (fun _ => .menus s (ceiling q) i) := by
  have a := unaryRun s.env.side (.menu s (ceiling q) i)
    (fun n => if n = 0 then none else some (.proposals s (ceiling q) i n))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (by intro n w o; cases n <;> rfl) w o
  unfold Reads menuCost
  apply Trace.join (a.more (Nat.succ_le_succ hw))
  simp only [Wire.menu,Field.list,erase]
  change Trace _ _ (target _ _ _ _ (((readHeader w).bind
    (fun v => ((Field.dest q).list.readN v.1 v.2).1)).bind _))
  cases e : readHeader w with
  | none => exact Trace.refl _ _
  | some v =>
    obtain ⟨n,r⟩ := v
    rw [(readHeader_iff ..).mp e,putHeader_length] at hw
    cases n with
    | zero => exact Trace.refl _ _
    | succ m =>
      have h := proposals s i q B hq cap (m+1) r (save s.env.side (putHeader (m+1) []) o) (by omega)
      apply Trace.join (h.more (Nat.mul_le_mul_right _ (show m+1 ≤ B by omega)))
      rw [Option.bind_some]
      dsimp only
      cases t : ((Field.dest q).list.readN (m+1) r).1 with
      | none => exact Trace.refl _ _
      | some v =>
        obtain ⟨xs,u⟩ := v
        have len := ((Field.dest q).list.readN_iff ..).mp t
        have pos : 0 < xs.length := by omega
        simp only [manyTarget,Option.bind_some,dif_pos pos,success,target,Field.count,save_append]
        simp only [
          len.1]
        exact Trace.one rfl

end ATL.Encoding.Listed.Relation.Reader
