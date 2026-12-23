import ATL.Encoding.ArrivalCommonRadixLedger

/-! Functional source interface for the radix row machine. The label
and menu query leaves the table bits and all later data untouched. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Source
open Block Setup
variable {k p q : Nat}

def headers (ds : List Nat) := ds.flatMap fun d => putHeader d []

theorem heads (d : Menus k) :
    (positive.seq k).bits d = headers (radices d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change putHeader (d 0).val [] ++ (positive.seq k).bits (tailMenus d) = _
    rw [ih,radices]
    rfl

theorem cut (d : Menus k) (a : Fin k) :
    radices d = (radices d).take a.val ++ (d a).val :: (radices d).drop (a.val+1) := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ b =>
      rw [radices,Fin.val_succ,List.take_succ_cons,List.drop_succ_cons,List.cons_append]
      exact congrArg (List.cons (d 0).val) (ih (tailMenus d) b)

def rest (r : GameRow k p q) (u : Word) := (tableBlock q r.menus).bits r.next ++ u

theorem split_row (r : GameRow k p q) (a : Fin k) (u : Word) :
    let ds := radices r.menus
    r.bits ++ u = r.labels.toList ++ (headers (ds.take a.val) ++
      putHeader (r.menus a).val (headers (ds.drop (a.val+1)) ++ rest r u)) := by
  intro ds
  have e := congrArg headers (cut r.menus a)
  unfold headers at e
  rw [List.flatMap_append,List.flatMap_cons] at e
  rw [GameRow.bits,heads,headers,e]
  simp only [headers,ds,rest,List.append_assoc,← putHeader_append,List.nil_append]

def operands (d : Menus k) (a : Fin k) (i base domain : Nat) : Args :=
  let ds := radices d
  ⟨ds.take a.val,ds.drop (a.val+1),i,(d a).val-1,base,domain⟩

def frame (p : Args) := true :: putHeader (indexWidth p.domain) (RadixRow.frame p.source.reverse)

def copy (w : Word) := (RadixRow.literal w).flatMap RadixRow.code

def shared (d : Menus k) (base domain : Nat) :=
  match (List.finRange k).find? fun a => (d a).val == 1 with
  | none => copy [false]
  | some a => frame (operands d a 0 base domain)

def menu (d : Menus k) (base domain : Nat) (a : Fin k) :=
  if (d a).val = 1 then copy [false]
  else copy (putHeader (d a).val []) ++ (List.finRange (d a).val).flatMap fun i =>
    frame (operands d a i.val base domain)

def program (v : Word) (d : Menus k) (base domain : Nat) :=
  copy v ++ (shared d base domain ++ (List.finRange k).flatMap (menu d base domain))

def compile (k p base domain : Nat) (w : Word) : Option (Word × Word) := do
  let (v,t) ← readMask p w
  let (d,u) ← (positive.seq k).read t
  return (program v.toList d base domain,u)

theorem read_row (r : GameRow k p q) (base domain : Nat) (u : Word) :
    compile k p base domain (r.bits ++ u) =
      some (program r.labels.toList r.menus base domain,rest r u) := by
  simp only [compile,GameRow.bits,List.append_assoc,readMask_append,
    bind,Option.bind_some,roundTrip]
  rfl

variable (x : GameInput) (s : State x)

theorem shared_eq : shared (x.rows s).menus (Direct.base x s) x.game.copies.length =
    (RadixRow.shared x s).flatMap RadixRow.code := by
  have e : (List.finRange x.players.val).find? (fun a => ((x.rows s).menus a).val == 1) =
      choose x s := rfl
  unfold shared RadixRow.shared
  rw [e]
  cases choose x s with
  | none => rfl
  | some a => rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]; rfl

theorem menu_eq (a : Player x) :
    menu (x.rows s).menus (Direct.base x s) x.game.copies.length a =
      (RadixRow.menu x s a).flatMap RadixRow.code := by
  unfold menu RadixRow.menu
  by_cases h : x.game.moveCount s a = 1
  · have g : ((x.rows s).menus a).val = 1 := h
    rw [if_pos g,if_pos h]; rfl
  · have g : ((x.rows s).menus a).val ≠ 1 := h
    rw [if_neg g,if_neg h,List.flatMap_append,List.flatMap_map]
    rfl

theorem stream :
    program (x.rows s).labels.toList (x.rows s).menus (Direct.base x s) x.game.copies.length =
      (RadixRow.commands x s).flatMap RadixRow.code := by
  rw [program,shared_eq,funext (menu_eq x s),RadixRow.commands,List.flatMap_append,
    List.flatMap_append,List.flatMap_assoc]
  rfl

theorem compiled (u : Word) :
    compile x.players.val x.atoms.val (Direct.base x s) x.game.copies.length
      ((x.rows s).bits ++ u) =
      some ((RadixRow.commands x s).flatMap RadixRow.code,rest (x.rows s) u) := by
  rw [read_row,stream]

end ATL.Encoding.Listed.Forward.Common.Restricted.Source
