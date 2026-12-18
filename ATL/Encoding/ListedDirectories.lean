import ATL.Encoding.ListedTrace

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

variable {α : Type} {d : Nat} {c : Field α} {f : Word → Trace α}

def many (g : Word → Trace α) : Nat → Word → Trace (List α)
  | 0, u => pureT [] u
  | n+1, u => seqT (g u) fun a v => seqT (many g n v) fun xs => pureT (a :: xs)

theorem many_ok (h : ∀ u, Sound d u (c.run u) (f u)) (n : Nat) (u : Word) :
    Sound d u (c.readN n u) (many f n u) := by
  induction n generalizing u with
  | zero => exact done ..
  | succ n ih =>
    rw [many,Field.readN]
    exact join (h u) fun _ v => join (ih v) fun _ _ => done ..

def counted (g : Word → Trace α) (u : Word) := seqT (unary u) (many g)

theorem counted_ok (h : ∀ u, Sound 0 u (c.run u) (f u)) (u : Word) :
    Sound 0 u (c.list.run u) (counted f u) :=
  join (unary_ok u) (many_ok h)

def choices (q : Nat) (u : Word) : Trace (Menu q) :=
  seqT (counted (counted (dest q)) u) fun xs r =>
    if h : 0 < xs.length then pureT ⟨xs,h⟩ r else failT

theorem choices_ok (q : Nat) (u : Word) : Sound 0 u ((menu q).run u) (choices q u) := by
  unfold choices menu
  apply join (counted_ok (counted_ok (dest_ok q)) u)
  intro xs r
  split
  · exact done ..
  · exact failed

def directory (g : Word → Trace α) (n : Nat) (u : Word) : Trace (Fin n → α) :=
  let t := seqT (many g n u) fun xs r =>
    if h : xs.length = n then pureT (Field.pack xs h) r else failT
  {t with slots := t.slots + if t.out.1.isSome then n else 0}

theorem flat_min (pos : ∀ a, 0 < (c.bits a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap c.bits).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have := pos a
    omega

theorem directory_ok (h : ∀ u, Sound d u (c.run u) (f u))
    (pos : ∀ a, 0 < (c.bits a).length) (n : Nat) (u : Word) :
    Sound (d+1) u ((c.directory n).run u) (directory f n u) := by
  let t := seqT (many f n u) fun xs r =>
    if e : xs.length = n then pureT (Field.pack xs e) r else failT
  have ht : Sound d u ((c.directory n).run u) t := by
    unfold t Field.directory
    apply join (many_ok h n u)
    intro xs r
    split
    · exact done ..
    · exact failed
  refine ⟨ht.erase, ?_, ht.reads, ht.exactBits⟩
  change t.slots + (if t.out.1.isSome then n else 0) ≤ (d+1)*t.bits
  rw [Nat.add_mul,Nat.one_mul,ht.erase]
  apply Nat.add_le_add ht.space
  split
  · rename_i e
    obtain ⟨⟨a,r⟩,ha⟩ := Option.isSome_iff_exists.mp e
    have eq := ht.exactBits a r ha
    simp only [Field.directory,erase,Option.bind_eq_some_iff] at ha
    obtain ⟨⟨xs,v⟩,hx,he⟩ := ha
    obtain ⟨len,hw⟩ := (c.readN_iff ..).mp hx
    simp only [dif_pos len,success,Option.some.injEq,Prod.mk.injEq] at he
    rw [hw,List.length_append,he.2] at eq
    have := flat_min pos xs
    omega
  · exact Nat.zero_le _

def line (k p q : Nat) (u : Word) : Trace (Row k p q) :=
  seqT (seqT (labels p u) fun l v =>
    seqT (directory (choices q) k v) fun ms => pureT (l,ms)) fun a =>
      pureT ⟨a.1,fun i => (a.2 i).val,fun i => (a.2 i).property⟩

theorem line_ok (k p q : Nat) (hp : 0 < p) (u : Word) :
    Sound 1 u ((row k p q hp).run u) (line k p q u) := by
  have pos : ∀ a, 0 < ((menu q).bits a).length := by
    intro a
    simp [menu,Field.list,Field.count,putHeader_length]
    omega
  unfold line row Field.iso Field.pair
  apply join _ (fun _ _ => done ..)
  apply join (liftDepth (labels_ok p hp u) (by decide))
  exact fun _ v => join (directory_ok (choices_ok q) pos k v) fun _ _ => done ..


def front (u : Word) : Trace Frame :=
  seqT (positive u) fun k a =>
  seqT (positive a) fun p b =>
  seqT (positive b) fun q c =>
  seqT (dest q.val c) fun s v =>
  seqT (directory (line k.val p.val q.val) q.val v) fun rs => pureT ⟨k,p,q,s,rs⟩

end ATL.Encoding.Listed.Wire.Pull
