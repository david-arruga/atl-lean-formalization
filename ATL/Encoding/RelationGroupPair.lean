import ATL.Encoding.RelationGroupSpace

/-! Feed both groupers from the converted destinations and a charged
copy of the reversed mask. Preserve point fields and the VM prefix. -/
namespace ATL.Encoding.Listed.Relation.VM.Indexed
open Forward Physical Validation

structure Saved where
  left : Tape
  right : Tape
  seed : Local.System Seed.PC

inductive State (K : Nat) where
  | numbers (s : Numbers.State K)
  | split (f : Saved) (l r x y : Tape) (s : Local.System Copies.PC)
  | join (f : Saved) (a b : Rows.State)
  | reject

variable {K : Nat}

def forward : Numbers.State K → State K
  | .convert f l r =>
    .split ⟨l.1.tapes.left,r.1.tapes.left,f.seed⟩ f.lmenu f.rmenu l.2.tapes.left r.2.tapes.left
      ⟨.fetch .send,{Rows.blank with pending := f.mask}⟩
  | _ => .reject

def tick : State K → State K
  | .numbers s => if Numbers.stopped s then forward s else .numbers (Numbers.tick s)
  | .split f l r x y s =>
    if Local.stopped Copies.prog s.phase then
      .join f (.row s.tapes.left l x (place [])) (.row s.tapes.right r y (place []))
    else .split f l r x y (Local.pulse Copies.prog s)
  | .join f a b => .join f (Rows.tick a) (Rows.tick b)
  | .reject => .reject

def stopped : State K → Bool
  | .join _ a b => Rows.stopped a && Rows.stopped b
  | .reject => true
  | _ => false

def machine (K : Nat) : Driver (State K) := ⟨tick,stopped⟩
def start (K : Nat) (w : Word) : State K := .numbers (Numbers.start K w)

def saved (z : Instance) : Saved :=
  ⟨place (Numeral.unary [z.left.start]),place (Numeral.unary [z.point]),Initial.ready z⟩

def answer (z : Instance) : State K :=
  .join (saved z) (Rows.endAt z.mask.toList [] (Rows.menus (Initial.left z)).reverse)
    (Rows.endAt z.mask.toList [] (Rows.menus (Initial.right z)).reverse)

def target (K : Nat) (w : Word) : State K :=
  match permitted K w with
  | none => .reject
  | some z => answer z

theorem mask (z : Instance) : Group.mask (selected z) = z.mask.toList := by
  apply List.ext_getElem
  · simp [Group.mask]
  intro j hj he
  simp only [Group.mask,List.getElem_map,List.getElem_finRange,Vector.getElem_toList,selected]
  rfl

theorem link (s : Numbers.State K) (h : (Numbers.machine K).stopped s = false) :
    (machine K).tick (.numbers s) = .numbers ((Numbers.machine K).tick s) := by
  change Numbers.stopped s = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

theorem splitLink (f : Saved) (l r x y : Tape) (s : Local.System Copies.PC)
    (h : (Driver.localTape Copies.prog).stopped s = false) :
    (machine K).tick (.split f l r x y s) =
      .split f l r x y ((Driver.localTape Copies.prog).tick s) := by
  change Local.stopped Copies.prog s.phase = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Relation.VM.Indexed
