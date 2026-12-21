import ATL.Encoding.RelationMenus

namespace ATL.Encoding.Listed.Relation.Reader

/-- Labels and the coalition mask are both exact-length blocks. -/
theorem vectorRun (a : Port) (start back : Nat → Nat → PC) (exit : Nat → PC)
    (missing : ∀ n i o, tick (atPC (start (n+1) i) [] o) = none)
    (bit : ∀ n i b w o, tick (atPC (start (n+1) i) (b::w) o) =
      atPC (start n (i+1)) w (save a [b] o))
    (turn : ∀ i w o, tick (atPC (start 0 i) w o) = atPC (back 0 i) w o)
    (pop : ∀ n i w o, tick (atPC (back n (i+1)) w o) = atPC (back (n+1) i) w o)
    (finish : ∀ n w o, tick (atPC (back n 0) w o) = atPC (exit n) w o)
    (n : Nat) (hn : 0 < n) (w : Word) (o : Logs) :
    Reads (2*n+2) (start n 0) w o a (Field.labels n hn) (fun _ => exit n) := by
  have move : ∀ m i u l, Trace (m+1) (atPC (start m i) u l)
      (if m ≤ u.length then atPC (back 0 (i+m)) (u.drop m) (save a (u.take m) l)
        else none) := by
    intro m i u l
    induction m generalizing u i l with
    | zero => simp; exact Trace.one (turn ..)
    | succ m ih =>
      cases u with
      | nil =>
        simp
        exact (Trace.one (missing ..)).more (by omega)
      | cons b u =>
        apply Trace.next (bit ..)
        simp only [List.length_cons,Nat.succ_le_succ_iff,List.drop_succ_cons,List.take_succ_cons,
          show b :: u.take m = [b] ++ u.take m from rfl,save_append,
          show i+m.succ = i+1+m by omega]
        exact ih _ _ _
  have reset : ∀ i j u l, Trace (i+1) (atPC (back j i) u l) (atPC (exit (j+i)) u l) := by
    intro i j u l
    induction i generalizing j with
    | zero => exact Trace.one (finish ..)
    | succ i ih =>
      rw [show j+i.succ = j+1+i by omega]
      exact Trace.next (pop ..) (ih _)
  unfold Reads
  rw [show 2*n+2 = (n+1)+(n+1) by omega]
  apply Trace.join (move n 0 w o)
  change Trace _ _ (target _ _ _ _ (readMask n w))
  unfold readMask
  by_cases h : n ≤ w.length
  · rw [if_pos h,dif_pos (by simp [Nat.min_eq_left h])]
    simp only [target,Field.labels,Vector.toList_mk]
    simpa using reset n 0 (w.drop n) (save a (w.take n) o)
  · rw [if_neg h,dif_neg (by simp; omega)]
    exact Trace.refl _ _

theorem maskRun (k p : Nat) (hk : 0 < k) (w : Word) (o : Logs) :
    Reads (2*k+2) (.mask k p 0) w o .mask (Field.labels k hk)
      (fun _ => .states ⟨.right,k,p⟩ 0) :=
  vectorRun .mask (fun n => .mask n p) (fun n => .rewind n p)
    (fun n => .states ⟨.right,n,p⟩ 0) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) k hk w o

theorem labelRun (a : Port) (k p j : Nat) (hp : 0 < p) (d w : Word) (o : Logs) :
    Reads (2*p+2) (.labels ⟨⟨a,k,p⟩,j⟩ d 0) w o a (Field.labels p hp)
      (fun _ => .menus ⟨⟨a,k,p⟩,j⟩ d 0) :=
  vectorRun a (fun n => .labels ⟨⟨a,k,n⟩,j⟩ d) (fun n => .restore ⟨⟨a,k,n⟩,j⟩ d)
    (fun n => .menus ⟨⟨a,k,n⟩,j⟩ d 0) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) p hp w o

end ATL.Encoding.Listed.Relation.Reader
