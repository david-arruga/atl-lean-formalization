import ATL.Complexity.ATSPrintIndexTables

/-! Recover the player count and mask width from a reversed row.
Reverse once to strip all the labels, reverse the remaining stream
to expose menu tags, then count the unescaped separators. -/
namespace ATL.Complexity.ATSPrintWidth
open Encoding ATSStack ATSPrintIndex ATSPrintIndex.Frame

inductive Label where | flip | tag | bit | back | count | skip | done
inductive Pin where | src | tmp | width | pred
  deriving DecidableEq

instance : Listing Label where
  data := [.flip,.tag,.bit,.back,.count,.skip,.done]
  mem i := by cases i <;> simp
instance : Listing Pin where
  data := [.src,.tmp,.width,.pred]
  mem i := by cases i <;> simp

private def action (q : Label) (s t : Op Bool) (x y : Op Bool := .stay) :
    Label × Edits Pin Bool :=
  (q,fun | .src => s | .tmp => t | .width => x | .pred => y)

def program (_seq : Bool) : Program Label Pin Bool where
  start := .flip
  answer := fun | .done => some true | _ => none
  instruction q c :=
    match q with
    | .flip =>
      match c .src with
      | some b => action .flip .pop (.push b)
      | none => action .tag .stay .stay
    | .tag =>
      if c .tmp == some true then action .bit .stay .pop
      else action .back .stay .pop
    | .bit => action .tag .stay .pop
    | .back =>
      match c .tmp with
      | some b => action .back (.push b) .pop
      | none => action .count .stay .stay
    | .count =>
      match c .src with
      | some false => action .count .pop .stay (.push true) (.push true)
      | some true => action .skip .pop .stay
      | none => action .done .stay .stay .stay .pop
    | .skip => action .count .pop .stay
    | .done => action .done .stay .stay
  input _ := none

def initial (t : Word) : Stacks Pin Bool := fun i => if i = .src then t else []
abbrev Point := State Label Pin Bool

def pos (q : Label) (s t : Word) (n : Nat := 0) : Point :=
  ⟨q,fun | .src => s | .tmp => t | _ => unary n⟩

def last (n : Nat) : Point :=
  ⟨.done,fun | .width => unary n | .pred => unary (n-1) | _ => []⟩

variable (seq : Bool)
local notation "go" => Program.Path (program seq)

theorem single {x y : Point} (c : ((program seq).tick x).control = y.control)
    (s : ∀ i, ((program seq).tick x).stacks i = y.stacks i) : go x 1 y := by
  apply Program.Path.step
  generalize (program seq).tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

theorem flip (s t : Word) :
    go (pos .flip s t) (s.length+1) (pos .tag [] (s.reverse ++ t)) := by
  induction s generalizing t with
  | nil => exact single seq rfl (by intro i; cases i <;> rfl)
  | cons b s ih =>
    have u : go (pos .flip (b :: s) t) 1 (pos .flip s (b :: t)) :=
      single seq rfl (by intro i; cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (u.trans (ih _)).mono (by simp only [List.length_cons]; omega)

theorem strip (l w : Word) :
    go (pos .tag [] (Prefix.input l w)) (2*l.length+1) (pos .back [] w) := by
  induction l with
  | nil => exact single seq rfl (by intro i; cases i <;> rfl)
  | cons b l ih =>
    have a : go (pos .tag [] (Prefix.input (b :: l) w)) 1
        (pos .bit [] (b :: Prefix.input l w)) :=
      single seq rfl (by intro i; cases i <;> rfl)
    have h : go (pos .bit [] (b :: Prefix.input l w)) 1
        (pos .tag [] (Prefix.input l w)) :=
      single seq rfl (by intro i; cases i <;> rfl)
    exact ((a.trans h).trans ih).mono (by simp only [List.length_cons]; omega)

theorem back (t s : Word) :
    go (pos .back s t) (t.length+1) (pos .count (t.reverse ++ s) []) := by
  induction t generalizing s with
  | nil => exact single seq rfl (by intro i; cases i <;> rfl)
  | cons b t ih =>
    have u : go (pos .back s (b :: t)) 1 (pos .back (b :: s) t) :=
      single seq rfl (by intro i; cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (u.trans (ih _)).mono (by simp only [List.length_cons]; omega)

theorem skip (w s : Word) (n : Nat) :
    go (pos .count ((payload w).reverse ++ s) [] n) (2*w.length) (pos .count s [] n) := by
  induction w using IndexOrder.snoc_induction with
  | nil => exact .refl _
  | append_singleton w b ih =>
    have x : payload (w ++ [b]) = payload w ++ [b,true] := List.flatMap_append
    rw [x,List.reverse_append,List.append_assoc]
    have a : go (pos .count (true :: b :: ((payload w).reverse ++ s)) [] n) 1
        (pos .skip (b :: ((payload w).reverse ++ s)) [] n) :=
      single seq rfl (by intro i; cases i <;> rfl)
    have h : go (pos .skip (b :: ((payload w).reverse ++ s)) [] n) 1
        (pos .count ((payload w).reverse ++ s) [] n) :=
      single seq rfl (by intro i; cases i <;> rfl)
    exact ((a.trans h).trans ih).mono (by simp only [List.length_append,List.length_singleton]; omega)

theorem count {α : Type} (wire : α → Word) (xs : List α) (n : Nat) :
    go (pos .count (stream wire xs).reverse [] n) ((stream wire xs).length+1)
      (last (n+xs.length)) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = us
  induction us generalizing n with
  | nil =>
    cases n <;> exact single seq rfl (by intro i; cases i <;> rfl)
  | cons v us ih =>
    rw [List.reverse_cons]
    let xs := us.reverse
    have x : stream wire (xs ++ [v]) = stream wire xs ++ frame (wire v) := by
      simp only [stream,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have y : (frame (wire v)).reverse = false :: (payload (wire v)).reverse := by
      rw [frame,List.reverse_append]; rfl
    rw [x,List.reverse_append,y,List.cons_append]
    let s := (stream wire xs).reverse
    have a : go (pos .count (false :: ((payload (wire v)).reverse ++ s)) [] n) 1
        (pos .count ((payload (wire v)).reverse ++ s) [] (n+1)) :=
      single seq rfl (by intro i; cases i <;> rfl)
    rw [show n+(xs ++ [v]).length = n+1+xs.length by simp; omega]
    exact ((a.trans (skip seq _ s _)).trans (ih _)).mono
      (by rw [List.length_append,frame_length]; unfold xs; omega)

theorem extract {α : Type} (wire : α → Word) (xs : List α) (l : Word) :
    let w := Prefix.input l (stream wire xs)
    go ⟨(program seq).start,initial w.reverse⟩ (3*w.length+3) (last xs.length) := by
  let w := Prefix.input l (stream wire xs)
  have f := flip seq w.reverse []
  have e : pos .flip w.reverse [] = ⟨(program seq).start,initial w.reverse⟩ := by
    apply congrArg (State.mk _)
    funext k; cases k <;> rfl
  rw [e,List.reverse_reverse,List.append_nil,List.length_reverse] at f
  have b := back seq (stream wire xs) []
  rw [List.append_nil] at b
  have c := count seq wire xs 0
  rw [Nat.zero_add] at c
  exact (((f.trans (strip seq l _)).trans b).trans c).mono
    (by simp only [w,Prefix.input_length]; omega)

theorem row {k p N : Nat} (x : Listed.Row k p N) :
    go ⟨(program seq).start,initial (rowInput x).reverse⟩
      (3*(rowInput x).length+3) (last k) := by
  have h := extract seq menuInput ((List.finRange k).map x.moves) x.labels.toList
  dsimp only at h
  rw [List.length_map,List.length_finRange] at h
  exact h

theorem path {k N : Nat} (x : Listed.Row k (if seq then 2 else 1) N) :
    let P := program seq
    ∃ y, P.Path ⟨P.start, initial (rowInput x).reverse⟩ (10*((rowInput x).length+1)) y ∧
      P.answer y.control = some true ∧ y.stacks .width = unary k ∧ y.stacks .pred = unary (k-1) :=
  ⟨last k, (row seq x).mono (by omega), rfl, rfl, rfl⟩

end ATL.Complexity.ATSPrintWidth
