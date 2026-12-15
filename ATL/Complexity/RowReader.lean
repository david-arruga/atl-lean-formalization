import ATL.Complexity.TableRead

/-! A complete row on the original input. Only the reusable field
contract refers to the internal tape representation. -/
namespace ATL.Complexity.RowReader
open Encoding Block Skip DecisionSeq TapeReader FrameEntry BitSlot TableCycle

def body (k q : Nat) (w : Word) : Option Word := do
  let (d,s) ← (positive.seq k).read w
  RowScan.successors q (entries d) s

def parse (k p q : Nat) (w : Word) : Option Word :=
  (RowScan.mask p w).bind (body k q)

theorem agrees (k p q : Nat) (w : Word) : parse k p q w = RowScan.row k p q w := by
  apply Option.ext
  intro r
  rw [RowScan.exact_row k p q w r]
  simp only [parse,body,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,a,⟨d,s⟩,b,c⟩
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp a
    dsimp only at c
    obtain ⟨f,rfl⟩ := (RowScan.successors_iff ..).mp c
    rw [((positive.seq k).exactRead ..).mp b]
    exact ⟨⟨v,d,f⟩,by simp [rowBlock,GameRow.bits]⟩
  · rintro ⟨⟨v,d,f⟩,rfl⟩
    let s := (tableBlock q d).bits f ++ r
    exact ⟨(positive.seq k).bits d ++ s,(RowScan.mask_iff ..).mpr
      ⟨v,by simp [rowBlock,GameRow.bits,s]⟩,(d,s),roundTrip ..,
      (RowScan.successors_iff ..).mpr ⟨f,rfl⟩⟩

variable {n q : Nat} {M : Machine n 3} {b : Nat → Nat}

def Fields (M : Machine n 3) (q : Nat) (b : Nat → Nat) (k : Positive) (a : Word) : Prop :=
  ∀ (v : Word) (d : Menus k.val) (w : Word),
    Field M q d (context (a ++ v)) (window w) (b ((a ++ v) ++ (bits d ++ w)).length) w

theorem menu {k : Positive} {a : Word} (spec : Fields M q b k a) (v w : Word)
    (h : ∃ g, a ++ v = positive.bits k ++ g) :
    let u := a ++ v
    Reads (TableRead.machine M) (u ++ w) u.length (body k.val q w)
      (TableRead.budget (u ++ w).length (b (u ++ w).length)) := by
  dsimp only
  unfold body
  cases e : (positive.seq k.val).read w with
  | none =>
    apply TableRead.reject _ _ h
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro r a
    obtain ⟨d,rfl⟩ := (RowFields.menus_iff ..).mp a
    rw [roundTrip] at e
    contradiction
  | some t =>
    obtain ⟨d,s⟩ := t
    rw [((positive.seq k.val).exactRead ..).mp e]
    exact TableRead.read h (spec v d s)

abbrev machine (M : Machine n 3) := follow (CountControl.machine false) (TableRead.machine M)

def cost (b : Nat → Nat) (n : Nat) := RowFields.delay n + TableRead.budget n (b n)

theorem reads (k p : Positive) (g w : Word)
    (spec : Fields M q b k (positive.bits k ++ (positive.bits p ++ g))) :
    let a := positive.bits k ++ (positive.bits p ++ g)
    Reads (machine M) (a ++ w) a.length (RowScan.row k.val p.val q w)
      (cost b (a ++ w).length) := by
  let a := positive.bits k ++ (positive.bits p ++ g)
  dsimp only
  rw [← agrees,parse]
  apply chain (N := TableRead.machine M) (RowFields.mask k p g w)
  intro t h
  obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp h
  have x := menu spec v.toList t ⟨positive.bits p ++ (g ++ v.toList),by simp⟩
  rw [← List.append_assoc a,List.length_append,Nat.add_sub_cancel]
  simpa only [a,List.length_append] using x

end ATL.Complexity.RowReader
