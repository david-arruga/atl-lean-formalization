import ATL.Encoding.ListedIndexStaging

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost


variable {α β : Type}

structure Balanced (j : Job α) : Prop where
  copies : j.work.copies = j.work.indexCells + j.work.labelSlots
  le : j.work.conses ≤ j.work.staged
  full : ∀ a r, j.trace.out.1 = some (a,r) → j.work.conses = j.work.staged

theorem balanced_free (t : Trace α) : Balanced (free t) := by
  constructor <;> simp [free]

theorem balanced_bind {x : Job α} {f : α → Word → Job β}
    (h : Balanced x) (k : ∀ a r, Balanced (f a r)) : Balanced (bindJ x f) := by
  cases e : x.trace.out.1 with
  | none =>
    constructor
    · simpa only [bindJ,e] using h.copies
    · simpa only [bindJ,e] using h.le
    · simp [bindJ,e]
  | some v =>
    obtain ⟨a,r⟩ := v
    have j := k a r
    constructor
    · simp only [bindJ,e,add,h.copies,j.copies]; omega
    · simp only [bindJ,e,add]; exact Nat.add_le_add h.le j.le
    · simp only [bindJ,e,add]
      intro b u hb
      rw [h.full _ _ e,j.full _ _ hb]

theorem balanced_collect {f : Word → Job α} (h : ∀ u, Balanced (f u))
    (scan : Bool) (n : Nat) (u : Word) : Balanced (collect scan f n u) := by
  induction n generalizing u with
  | zero => exact balanced_free _
  | succ n ih =>
    rw [collect]
    let y := bindJ (f u) fun a v => bindJ (collect scan f n v) fun xs r => free (pureT (a :: xs) r)
    have b : Balanced y := balanced_bind (h u) fun _ v =>
      balanced_bind (ih v) fun _ _ => balanced_free _
    change Balanced (charge scan (f u) y)
    unfold charge
    split
    · constructor
      · simp [add,b.copies]
      · have := b.le
        simp only [add]
        split <;> omega
      · intro a r e
        change y.trace.out.1 = _ at e
        simp [add,e,b.full a r e]
    · exact b

theorem balanced_pack {f : Word → Job α} (h : ∀ u, Balanced (f u))
    (n : Nat) (u : Word) : Balanced (packJ f n u) := by
  simp only [packJ,Directory.indexed_eq]
  have b := balanced_bind (balanced_collect h true n u)
    (f := fun xs r => free (if e : xs.length = n then pureT (Field.pack xs e) r else failT))
    (fun _ _ => balanced_free _)
  exact ⟨b.copies,b.le,b.full⟩

theorem balanced_idx (q : Nat) (u : Word) : Balanced (idx q u) := by
  constructor <;> simp [idx,prefixWork]

theorem balanced_menu (q : Nat) (u : Word) : Balanced (menuJ q u) := by
  unfold menuJ
  apply balanced_bind _ (fun _ _ => balanced_free _)
  apply balanced_bind (balanced_free _)
  intro n v
  apply balanced_collect
  intro r
  exact balanced_bind (balanced_free _) (balanced_collect (balanced_idx q) false)

theorem balanced_row (k p q : Nat) (u : Word) : Balanced (rowJ k p q u) := by
  unfold rowJ
  apply balanced_bind _ (fun _ _ => balanced_free _)
  apply balanced_bind
  · constructor <;> simp [label,fixedJ,prefixWork]
  · exact fun _ v => balanced_bind (balanced_pack (balanced_menu q) k v)
      fun _ _ => balanced_free _

theorem balanced_frame (u : Word) : Balanced (frameJ u) := by
  unfold frameJ
  apply balanced_bind (balanced_free _)
  intro k a
  apply balanced_bind (balanced_free _)
  intro p b
  apply balanced_bind (balanced_free _)
  intro q c
  apply balanced_bind (balanced_idx _ _)
  intro s v
  exact balanced_bind (balanced_pack (balanced_row k.val p.val q.val) _ _) fun _ _ => balanced_free _

def Clean (x : Work) := x.copies = x.indexCells + x.labelSlots ∧ x.staged = x.conses

theorem clean_token (k p : Nat) (u : Word) : Clean (tokenJ k p u).work := by
  unfold tokenJ
  split <;> simp [Clean,free,idx,prefixWork]

theorem clean_tree (k p t m : Nat) (u : Word) : Clean (tree k p t m u).work := by
  induction t generalizing m u with
  | zero => cases m <;> exact ⟨rfl,rfl⟩
  | succ t ih =>
    cases m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m =>
      rw [tree,bindJ]
      split
      · exact clean_token ..
      · rename_i a r _
        obtain ⟨h₁,h₂⟩ := clean_token k p u
        obtain ⟨h₃,h₄⟩ := ih (m+a) r
        simp only [Clean,add,h₁,h₂,h₃,h₄]
        exact ⟨by omega,trivial⟩

theorem accounting (u : Word) :
    let w := (executeJ u).work
    w.copies = w.indexCells + w.labelSlots ∧ w.conses ≤ w.staged ∧
      (w.conses < w.staged → (frame.run u).1 = none) := by
  have b := balanced_frame u
  unfold executeJ
  dsimp only
  split
  · rename_i e
    rw [(frame_ok _).erase,(front_ok _).erase] at e
    exact ⟨b.copies,b.le,fun _ => e⟩
  · rename_i g r e
    have q : Clean (queryJ g r).work := clean_tree ..
    simp only [add,b.copies,b.full g r e,q.1,q.2]
    omega

theorem complete_frame (g : Frame) (u : Word) :
    Clean (executeJ (frame.bits g ++ u)).work := by
  obtain ⟨eq,le,lt⟩ := accounting (frame.bits g ++ u)
  rw [frame.roundTrip] at lt
  exact ⟨eq,Nat.le_antisymm (Nat.le_of_not_gt (fun h => by cases lt h)) le⟩

end ATL.Encoding.Listed.Wire.Pull.Local
