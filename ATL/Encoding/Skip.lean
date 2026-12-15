import ATL.Encoding.GameBounds

/-! Drop the fields of a block without building its decoded value. -/
namespace ATL.Encoding.Skip
open Block

abbrev Reader := Word → Option Word

def Exact {α : Type} (s : Reader) (c : Block α) : Prop :=
  ∀ w r, s w = some r ↔ ∃ a, w = c.bits a ++ r

def dropValue {α : Type} (c : Block α) : Reader := fun w => (c.read w).map Prod.snd

theorem drop_exact {α : Type} (c : Block α) : Exact (dropValue c) c := by
  intro w r
  simp only [dropValue,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨a,t⟩,h,rfl⟩
    exact ⟨a,(c.exactRead ..).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨(a,r),(c.exactRead ..).mpr h,rfl⟩

def many (s : Reader) : Nat → Reader
  | 0 => some
  | n+1 => fun w => (s w).bind (many s n)

theorem many_add (s : Reader) (m n : Nat) (w : Word) :
    many s (m+n) w = (many s m w).bind (many s n) := by
  induction m generalizing w with
  | zero => simp [many]
  | succ m ih => rw [Nat.succ_add,many,many,Option.bind_assoc]; rw [funext ih]

theorem many_mul (s : Reader) (m n : Nat) :
    many s (m*n) = many (many s m) n := by
  induction n with
  | zero => simp [many]
  | succ n ih =>
    funext w
    rw [Nat.mul_succ,Nat.add_comm,many_add,ih,many]

theorem transport {α β : Type} {s : Reader} {c : Block α} (e : Exact s c)
    (f : β → α) (g : α → β) (l : ∀ b, g (f b) = b) (r : ∀ a, f (g a) = a) :
    Exact s (c.transport f g l r) := by
  intro w t
  rw [e]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨g a,by simp [Block.transport,r]⟩
  · rintro ⟨b,h⟩
    exact ⟨f b,h⟩

theorem seq {α : Type} {s : Reader} {c : Block α} (e : Exact s c) (n : Nat) :
    Exact (many s n) (c.seq n) := by
  induction n with
  | zero =>
    intro w r
    simp only [many,Block.seq,Option.some.injEq,List.nil_append]
    exact ⟨fun h => ⟨fun i => Fin.elim0 i,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [Block.seq]
    apply transport
    intro w r
    rw [many,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨t,h,j⟩
      obtain ⟨a,rfl⟩ := (e ..).mp h
      obtain ⟨b,rfl⟩ := (ih ..).mp j
      exact ⟨(a,b),by simp [pair]⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨_,(e ..).mpr ⟨a,List.append_assoc ..⟩,(ih ..).mpr ⟨b,rfl⟩⟩

theorem table {k : Nat} (q : Nat) (d : Menus k) :
    Exact (many (dropValue (index q)) (entries d)) (tableBlock q d) := by
  induction k with
  | zero =>
    rw [tableBlock]
    apply transport
    simpa [entries,many,funext_iff] using drop_exact (index q)
  | succ k ih =>
    rw [entries,many_mul,tableBlock]
    exact transport (seq (ih (tailMenus d)) _) _ _ _ _

end ATL.Encoding.Skip
