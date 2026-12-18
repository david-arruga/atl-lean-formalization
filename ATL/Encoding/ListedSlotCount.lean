import ATL.Encoding.ListedDirectories

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

variable {α β : Type}

theorem split_seq {t : Trace α} {f : α → Word → Trace β} {b : β} {u : Word}
    (h : (seqT t f).out.1 = some (b,u)) :
    ∃ a r, t.out.1 = some (a,r) ∧ (f a r).out.1 = some (b,u) ∧
      (seqT t f).slots = t.slots + (f a r).slots := by
  cases e : t.out.1 with
  | none => simp [seqT,e] at h
  | some v =>
    obtain ⟨a,r⟩ := v
    exact ⟨a,r,rfl,by simpa only [seqT,e] using h, by simp [seqT,e]⟩

def Pays (t : Trace α) (n : Nat) := ∀ a r, t.out.1 = some (a,r) → t.slots = n

theorem pays_seq {t : Trace α} {f : α → Word → Trace β} {n m : Nat}
    (h : Pays t n) (k : ∀ a r, Pays (f a r) m) : Pays (seqT t f) (n+m) := by
  intro b u e
  obtain ⟨a,r,ha,hb,eq⟩ := split_seq e
  rw [eq,h _ _ ha,k _ _ _ _ hb]

theorem pays_zero {w : Word} {x : Run α} {t : Trace α} (h : Sound 0 w x t) : Pays t 0 := by
  intro _ _ _
  simpa using h.space

theorem pays_many {f : Word → Trace α} {m : Nat} (h : ∀ u, Pays (f u) m)
    (n : Nat) (u : Word) : Pays (many f n u) (n*m) := by
  induction n generalizing u with
  | zero => simp [Pays,many,pureT]
  | succ n ih =>
    rw [many,Nat.succ_mul,Nat.add_comm]
    apply pays_seq (h u)
    intro a v
    simpa using pays_seq (ih v) (f := fun xs => pureT (a :: xs))
      (m := 0) (fun _ _ => by simp [Pays,pureT])

theorem pays_directory {f : Word → Trace α} {m : Nat} (h : ∀ u, Pays (f u) m)
    (n : Nat) (u : Word) : Pays (directory f n u) (n*(m+1)) := by
  intro a r e
  unfold directory at e ⊢
  dsimp only at e ⊢
  rw [e, Nat.mul_add, Nat.mul_one]
  obtain ⟨xs,v,hx,he,eq⟩ := split_seq e
  rw [eq,pays_many h _ _ _ _ hx]
  split <;> simp [pureT,failT]

theorem pays_line (k p q : Nat) (hp : 0 < p) (u : Word) : Pays (line k p q u) k := by
  have hm := pays_directory (fun r => pays_zero (choices_ok q r)) k
  simp only [Nat.zero_add,Nat.mul_one] at hm
  unfold line
  apply pays_seq (n := k) (m := 0) _ (fun _ _ => by simp [Pays,pureT])
  intro b r e
  obtain ⟨a,v,hl,hv,eq⟩ := split_seq e
  obtain ⟨ms,t,hs,_,eq'⟩ := split_seq hv
  rw [eq,eq',hm v _ _ hs,pays_zero (labels_ok p hp u) _ _ hl]
  simp [pureT]

theorem pays_front (u : Word) (g : Frame) (v : Word)
    (ok : (front u).out.1 = some (g,v)) :
    (front u).slots = g.states.val * (g.players.val+1) := by
  unfold front at ok ⊢
  obtain ⟨k,a,_,h₁,e₁⟩ := split_seq ok
  obtain ⟨p,b,_,h₂,e₂⟩ := split_seq h₁
  obtain ⟨q,c,_,h₃,e₃⟩ := split_seq h₂
  obtain ⟨s,r,_,h₄,e₄⟩ := split_seq h₃
  obtain ⟨rs,t,h,he,e₅⟩ := split_seq h₄
  cases he
  rw [e₁,e₂,e₃,e₄,e₅,pays_directory (pays_line k.val p.val q.val p.property) _ _ _ _ h]
  simp [pureT,positive,dest,fixed]

theorem row_floor (k p q : Nat) (hp : 0 < p) (xs : List (Row k p q)) :
    xs.length * (k+1) ≤ (xs.flatMap (row k p q hp).bits).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append,row_length]
    omega

/-- A complete row has a label bit to pay for the enclosing directory slot. -/
theorem rows_ok (k p q : Block.Positive) (u : Word) :
    Sound 1 u ((rows k p q).run u) (directory (line k.val p.val q.val) q.val u) := by
  let c := row k.val p.val q.val p.property
  let f := line k.val p.val q.val
  let t := seqT (many f q.val u) fun xs r =>
    if h : xs.length = q.val then pureT (Field.pack xs h) r else failT
  have ht : Sound 1 u ((rows k p q).run u) t := by
    unfold t rows Field.directory
    apply join (many_ok (line_ok k.val p.val q.val p.property) _ _)
    intro xs r
    split
    · exact done ..
    · exact failed
  refine ⟨ht.erase, ?_,ht.reads,ht.exactBits⟩
  rw [Nat.one_mul]
  cases e : (directory f q.val u).out.1 with
  | none =>
    change t.out.1 = none at e
    change t.slots + (if t.out.1.isSome then q.val else 0) ≤ t.bits
    simp only [e,Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero]
    simpa using ht.space
  | some v =>
    obtain ⟨a,r⟩ := v
    have pay := pays_directory (pays_line k.val p.val q.val p.property) q.val u a r e
    rw [pay]
    change t.out.1 = _ at e
    rw [ht.erase] at e
    have eq := ht.exactBits a r e
    change q.val * (k.val+1) ≤ t.bits
    change ((c.directory q.val).run u).1 = _ at e
    simp only [Field.directory,erase,Option.bind_eq_some_iff] at e
    obtain ⟨⟨xs,v⟩,hx,he⟩ := e
    obtain ⟨len,hw⟩ := (c.readN_iff ..).mp hx
    simp only [dif_pos len,success,Option.some.injEq,Prod.mk.injEq] at he
    rw [hw,List.length_append,he.2] at eq
    have floor := row_floor k.val p.val q.val p.property xs
    rw [len] at floor
    exact Nat.le_trans floor (Nat.le_of_eq (Nat.add_right_cancel eq.symm))

theorem front_ok (u : Word) : Sound 1 u (frame.run u) (front u) := by
  unfold front frame
  apply join (liftDepth (positive_ok u) (by decide))
  intro k a
  apply join (liftDepth (positive_ok a) (by decide))
  intro p b
  apply join (liftDepth (positive_ok b) (by decide))
  intro q c
  apply join (liftDepth (dest_ok q.val c) (by decide))
  intro s v
  exact join (rows_ok k p q v) fun _ _ => done ..

theorem front_size (g : Frame) (u : Word) :
    (front (frame.bits g ++ u)).bits = (frame.bits g).length := by
  have := (front_ok _).exactBits g u (frame.roundTrip g u)
  rw [List.length_append] at this
  exact Nat.add_right_cancel this

theorem discarded (g : Frame) (u : Word) :
    (front (frame.bits g ++ u)).slots = g.states.val * (g.players.val+1) :=
  pays_front _ g u (by rw [(front_ok _).erase]; exact frame.roundTrip ..)

end ATL.Encoding.Listed.Wire.Pull
