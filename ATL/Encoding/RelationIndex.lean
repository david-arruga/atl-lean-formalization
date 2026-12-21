import ATL.Encoding.RelationDigits

namespace ATL.Encoding.Listed.Relation.Reader
open ATL.Complexity.IndexOrder Wire.Pull.Arithmetic

variable (r : Return) (o : Logs)

theorem compareRun (w d a u : Word) (ok : Bool) (len : a.length = u.length) :
    Trace (u.length+1) (atPC (.compare r d a u ok) w o)
      (if (compareDigits u a ok).1 then atPC (resumeAt r (a.reverse ++ d)) w o else none) := by
  induction u generalizing d a ok with
  | nil =>
    simp at len
    subst a
    cases ok <;> exact Trace.one rfl
  | cons b u ih =>
    cases a with
    | nil => simp at len
    | cons c a =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.reverse_cons,List.append_assoc,compareDigits]
      exact Trace.next rfl (ih (c::d) a (update ok c b) len)

theorem collect (w d a u v : Word) (len : d.length = u.length) :
    Trace (u.length+1) (atPC (.index r d a v) (u ++ w) o)
      (atPC (.compare r [] (d.reverse ++ a) (u.reverse ++ v) true) w (save r.port u o)) := by
  induction u generalizing d a v o with
  | nil =>
    simp at len
    subst d
    rw [save_nil]
    exact Trace.one rfl
  | cons b u ih =>
    cases d with
    | nil => simp at len
    | cons c d =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        show b::u = [b] ++ u from rfl,save_append]
      exact Trace.next rfl (ih (save r.port [b] o) d (c::a) (b::v) len)

theorem short (w d a v : Word) (len : w.length < d.length) :
    Trace (w.length+1) (atPC (.index r d a v) w o) none := by
  induction w generalizing d a v o with
  | nil => cases d with
    | nil => simp at len
    | cons => exact Trace.one rfl
  | cons b w ih =>
    cases d with
    | nil => simp at len
    | cons c d => exact Trace.next rfl (ih (save r.port [b] o) d (c::a) (b::v) (by simpa using len))

theorem indexRun (q : Nat) (hq : 0 < q) (w : Word) :
    Reads (2*indexWidth q+2) (.index r (ceiling q) [] []) w o r.port
      (Field.dest q) (fun _ => resumeAt r (ceiling q)) := by
  unfold Reads
  by_cases h : w.length < indexWidth q
  · have no : ((Field.dest q).run w).1 = none := by
      cases e : ((Field.dest q).run w).1 with
      | none => rfl
      | some z =>
        have a := suffix (Nat.le_refl _) e
        simp [Field.dest,Block.index,putIndex_length] at a
        omega
    rw [no]
    exact (short r o w (ceiling q) [] [] (by simpa)).more (by omega)
  obtain ⟨u,t,len,rfl⟩ : ∃ u t : Word, u.length = indexWidth q ∧ w = u ++ t :=
    ⟨w.take (indexWidth q),w.drop (indexWidth q),by simp [Nat.min_eq_left (Nat.le_of_not_gt h)],(List.take_append_drop ..).symm⟩
  have a := collect r o t (ceiling q) [] u [] (by simp [len])
  simp only [List.append_nil,ceiling,List.reverse_reverse] at a
  have b := compareRun r (save r.port u o) t [] (limit q) u.reverse true
    (by simp [limit,prepare_size,len])
  rw [List.append_nil,List.length_reverse] at b
  have g := a.join b
  have spec := check_ok q u len
  rw [check,representation] at spec
  dsimp only at spec
  by_cases good : value u < q
  · let i : Fin q := ⟨value u,good⟩
    have eq : u = (Field.dest q).bits i :=
      ATL.Complexity.IndexOrder.unique u ((Field.dest q).bits i) (by simp [len,Field.dest,Block.index,putIndex_length]) (index i).symm
    rw [if_pos (spec.mpr (by omega))] at g
    rw [((Field.dest q).exactRead _ i t).mpr (by rw [eq])]
    rw [target,← eq]
    exact g.more (by omega)
  · have no : ((Field.dest q).run (u++t)).1 = none := by
      change readIndex q (u++t) = none
      exact Option.eq_none_iff_forall_not_mem.mpr fun x hx =>
        good ((valid q u t len).mp (Option.isSome_iff_exists.mpr ⟨x,hx⟩))
    rw [if_neg (mt spec.mp (by omega))] at g
    rw [no]
    exact g.more (by omega)

end ATL.Encoding.Listed.Relation.Reader
