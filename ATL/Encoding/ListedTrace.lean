import ATL.Encoding.ListedEndpoint

/-! Source bit pulls and completed directory slots. Counts survive failure.
The depth parameter bounds the number of enclosing directories. -/
namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost
variable {α β : Type}

structure Trace (α : Type) where
  out : Run α
  bits : Nat
  slots : Nat

def pureT (a : α) (w : Word) : Trace α := ⟨success a w,0,0⟩
def failT : Trace α := ⟨reject,0,0⟩

def seqT (x : Trace α) (f : α → Word → Trace β) : Trace β :=
  match x.out.1 with
  | none => ⟨(none,x.out.2),x.bits,x.slots⟩
  | some (a,r) =>
    let y := f a r
    ⟨(y.out.1,x.out.2+y.out.2),x.bits+y.bits,x.slots+y.slots⟩

structure Sound (d : Nat) (w : Word) (x : Run α) (t : Trace α) : Prop where
  erase : t.out = x
  space : t.slots ≤ d*t.bits
  reads : t.bits ≤ w.length
  exactBits : ∀ a r, x.1 = some (a,r) → t.bits + r.length = w.length

variable {d : Nat} {w : Word} {x : Run α} {t : Trace α}

theorem done (a : α) (r : Word) : Sound d r (success a r) (pureT a r) := by
  constructor <;> simp [pureT, success]

theorem failed : Sound d w (reject (α := α)) failT := by
  constructor <;> simp [failT,reject]

theorem liftDepth (h : Sound d w x t) {e : Nat} (le : d ≤ e) : Sound e w x t :=
  { h with space := Nat.le_trans h.space (Nat.mul_le_mul_right _ le) }

theorem join {f : α → Word → Run β} {g : α → Word → Trace β}
    (h : Sound d w x t) (k : ∀ a r, Sound d r (f a r) (g a r)) :
    Sound d w (step x f) (seqT t g) := by
  obtain ⟨eq,sp,rd,ex⟩ := h
  subst x
  cases e : t.out.1 with
  | none => constructor <;> simp [seqT,step,e,sp,rd]
  | some v =>
    obtain ⟨a,r⟩ := v
    have j := ex a r e
    obtain ⟨eq',sp',rd',ex'⟩ := k a r
    constructor
    · simp [seqT,step,e,eq']
    · simp only [seqT,e,Nat.mul_add]
      exact Nat.add_le_add sp sp'
    · simp only [seqT,e]; omega
    · simp only [seqT,step,e]
      intro b u h
      have := ex' b u h
      omega

def unary : Word → Trace Nat
  | [] => ⟨(none,1),0,0⟩
  | false :: r => ⟨(some (0,r),1),1,0⟩
  | true :: r =>
    let t := unary r
    ⟨(t.out.1.map (fun v => (v.1+1,v.2)),1),t.bits+1,0⟩

theorem unary_ok (u : Word) : Sound 0 u (Field.count.run u) (unary u) := by
  induction u with
  | nil => constructor <;> simp [Field.count,attempt,readHeader,unary,Nat.add_comm]
  | cons b r ih =>
    cases b
    · constructor <;> simp [Field.count,attempt,readHeader,unary,Nat.add_comm]
    · have eq := ih.erase
      have rd := ih.reads
      constructor
      · simp [unary,eq,Field.count,attempt,readHeader]
      · simp [unary]
      · simp [unary,rd]
      · intro a v hv
        simp only [Field.count,attempt,readHeader,Option.map_eq_some_iff] at hv
        obtain ⟨⟨n,z⟩,hn,h⟩ := hv
        cases h
        have := ih.exactBits n z hn
        simp only [unary,List.length_cons]
        omega

/-- Pull a prefix without measuring the untouched suffix. -/
def cut : Nat → Word → Trace Word
  | 0, u => ⟨(some ([],u),1),0,0⟩
  | _+1, [] => ⟨(none,1),0,0⟩
  | n+1, b :: u =>
    let t := cut n u
    ⟨(t.out.1.map (fun v => (b :: v.1,v.2)),1),t.bits+1,0⟩

theorem cut_spec (n : Nat) (u : Word) :
    cut n u = ⟨(if n ≤ u.length then some (u.take n,u.drop n) else none,1),min n u.length,0⟩ := by
  induction n generalizing u with
  | zero => simp [cut]
  | succ n ih =>
    cases u with
    | nil => simp [cut]
    | cons b u =>
      simp only [cut,ih,List.length_cons,Nat.succ_le_succ_iff,List.take_succ_cons,
        List.drop_succ_cons]
      split <;> simp <;> omega


def positive (u : Word) : Trace Block.Positive :=
  let t := unary u
  ⟨(t.out.1.bind fun v => if h : 0 < v.1 then some (⟨v.1,h⟩,v.2) else none,1),t.bits,0⟩

theorem positive_ok (u : Word) : Sound 0 u (Field.positive.run u) (positive u) := by
  have h := unary_ok u
  constructor
  · simp only [positive,h.erase]
    rfl
  · exact Nat.zero_le _
  · exact h.reads
  · intro a r e
    change Block.readPositive u = _ at e
    simp only [Block.readPositive,bind,Option.bind_eq_some_iff] at e
    obtain ⟨⟨n,v⟩,hn,hv⟩ := e
    split at hv
    · cases hv; exact h.exactBits n v hn
    · contradiction

def fixed (n : Nat) (f : Word → Option α) (u : Word) : Trace α :=
  let t := cut n u
  ⟨(t.out.1.bind (fun v => (f v.1).map fun a => (a,v.2)),1),t.bits,0⟩

theorem fixed_ok (n : Nat) (f : Word → Option α) (c : Field α)
    (one : ∀ u, (c.run u).2 = 1)
    (size : ∀ a, (c.bits a).length = n)
    (spec : ∀ v a, v.length = n → (f v = some a ↔ v = c.bits a)) (u : Word) :
    Sound 0 u (c.run u) (fixed n f u) := by
  simp only [fixed,cut_spec]
  constructor
  · apply Prod.ext _ (one u).symm
    apply Option.ext
    rintro ⟨a,r⟩
    rw [c.exactRead]
    split
    · rename_i h
      simp only [Option.bind_some, Option.map_eq_some_iff,Prod.mk.injEq]
      constructor
      · rintro ⟨b,hb,rfl,rfl⟩
        rw [← (spec _ _ (by simp [Nat.min_eq_left h])).mp hb,List.take_append_drop]
      · intro e
        have t := congrArg (List.take n) e
        have z := congrArg (List.drop n) e
        rw [← size a,List.take_left] at t
        rw [← size a,List.drop_left] at z
        rw [size] at t z
        exact ⟨a,(spec _ _ (by simp [Nat.min_eq_left h])).mpr t,rfl,z⟩
    · rename_i h
      simp only [Option.bind_none,reduceCtorEq,false_iff]
      intro e
      simp [e,size] at h
  · simp
  · exact Nat.min_le_right ..
  · intro a r h
    simp only [(c.exactRead ..).mp h,List.length_append,size]
    omega

def dest (q : Nat) := fixed (indexWidth q) (fun u => (readIndex q u).map Prod.fst)

theorem dest_ok (q : Nat) (u : Word) : Sound 0 u ((Field.dest q).run u) (dest q u) := by
  apply fixed_ok _ _ _ (fun _ => rfl) (by simp [Field.dest,Block.index,putIndex_length])
  intro v a len
  change _ ↔ v = putIndex a []
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨b,r⟩,h,rfl⟩
    rw [(readIndex_iff ..).mp h] at len ⊢
    simp [putIndex_length] at len
    simp [len]
  · rintro rfl
    exact ⟨_,readIndex_putIndex ..,rfl⟩

def labels (p : Nat) := fixed p (fun u => if h : u.length = p then
    some (⟨u.toArray,by simp [h]⟩ : Vector Bool p) else none)

theorem labels_ok (p : Nat) (hp : 0 < p) (u : Word) :
    Sound 0 u ((Field.labels p hp).run u) (labels p u) := by
  apply fixed_ok _ _ _ (fun _ => rfl) (by simp [Field.labels])
  intro v a len
  simp only [dif_pos len,Option.some.injEq,Field.labels]
  constructor
  · rintro rfl; simp
  · rintro rfl; simp [Vector.toList]

end ATL.Encoding.Listed.Wire.Pull
