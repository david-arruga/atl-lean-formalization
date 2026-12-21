import ATL.Encoding.ListedProjectTotal

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

/-- The original model transducer is specified on valid models. On an
invalid row it enters a separate absorbing control. -/
theorem fault_stable (s : State) (h : s.1 = .fault) (n : Nat) : run n s = s := by
  obtain ⟨m,d⟩ := s
  change m = .fault at h
  subst m
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem resolve_fault (r : Row k p q) (hk : 0 < k) (bad : ¬ r.Valid) (w o : Word) (n : Nat) :
    (run (Resolve.time r+1)
      (wired resolveWire .resolve (work w [] 0 p n 0) (Resolve.boot k q (Batch.table r) o true))).1 =
      .fault := by
  have h := segment Resolve.prog _ (resolveStep (work w [] 0 p n 0)) (Resolve.first r hk o)
  have no := Bool.eq_false_iff.mpr (mt r.run_ok.mp bad)
  rw [add _ (Resolve.time r),h,Resolve.finish,no]
  rfl

theorem single_fault (r : Row k p q) (hk : 0 < k) (hp : 0 < p) (bad : ¬ r.Valid)
    (w o : Word) (n : Nat) :
    (run (rowTime r) (.loop,work ((Wire.row k p q hp).bits r ++ w) o k p (n+1)
      (indexWidth q))).1 = .fault := by
  let d := indexWidth q
  let x := push r.labels.toList o
  let y := push (MenuControl.input r.menus) x
  have a := labels r.labels.toList (Batch.menus r ++ w) o k n d 0
  have b := back k n d 0 p (Batch.menus r ++ w) x
  rw [Vector.length_toList,Nat.zero_add] at a
  rw [Nat.zero_add] at b
  have g := join (join (join (join a b) (cut r w x n)) (dense r w x n)) (transfer r w y n)
  rw [native,List.append_assoc,rowTime,run,add _ (_+_)]
  exact (congrArg (fun s => (run (Resolve.time r+1) s).1) g).trans (resolve_fault r hk bad w y n)

theorem rows_fault (x : Source) (ss : List (Fin x.states.val)) (w o : Word)
    (bad : ∃ i ∈ ss, ¬ (x.rows i).Valid) :
    (run (elapsed x ss) (.loop,work (raw x ss ++ w) o x.players.val x.atoms.val ss.length
      (indexWidth x.states.val))).1 = .fault := by
  induction ss generalizing o with
  | nil => simp at bad
  | cons i ss ih =>
    rw [raw,List.flatMap_cons,List.append_assoc,List.length_cons,
      show elapsed x (i::ss) = rowTime (x.rows i)+elapsed x ss from rfl,add]
    by_cases ok : (x.rows i).Valid
    · rw [single _ x.players.property x.atoms.property ok]
      apply ih
      obtain ⟨j,h,g⟩ := bad
      exact ⟨j,(List.mem_cons.mp h).resolve_left (by rintro rfl; contradiction),g⟩
    · have h := single_fault (x.rows i) x.players.property x.atoms.property ok (raw x ss ++ w) o ss.length
      exact (congrArg Prod.fst (fault_stable _ h (elapsed x ss))).trans h

theorem invalid (x : Source) (bad : ¬ x.Valid) (w : Word) :
    (run (time x) (boot (source x ++ w))).1 = .fault := by
  have g : ∃ i ∈ List.finRange x.states.val, ¬ (x.rows i).Valid := by
    obtain ⟨i,h⟩ := Classical.not_forall.mp bad
    exact ⟨i,List.mem_finRange i,h⟩
  have t := rows_fault x _ w (push (head x) []) g
  rw [List.length_finRange] at t
  rw [input,List.append_assoc,time,add _ (_+_),add,head,header]
  exact (congrArg Prod.fst (fault_stable _ t 1)).trans t

end ATL.Encoding.Listed.Wire.Pull.Project.Model
