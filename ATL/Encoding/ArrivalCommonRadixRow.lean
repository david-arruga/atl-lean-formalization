import ATL.Encoding.ArrivalCommonRadixDispatch

/-! Compile one compact row without materializing its ordinary proposals.
Literal commands are restricted to labels and outer list framing.
A common list is generated at most once. Radix products, the gap and
the first address are computed inside the machine on each request. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow

def literal (v : Word) := v.map Command.copy

theorem literal_eq (v : Word) : (literal v).flatMap bits = v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change b :: (literal v).flatMap bits = _
    rw [ih]

variable (x : GameInput) (s : State x)

def request (a : Player x) (i : Act x s a) : Request :=
  ⟨Setup.args x s a i,(Setup.fits x s a i).1,(Setup.fits x s a i).2⟩

theorem request_eq (a : Player x) (i : Act x s a) :
    bits (.cell (request x s a i)) = (Field.dest x.game.copies.length).list.bits (cell x s a i) := by
  simp only [bits,request,Setup.target_eq,Stride.plan_eq]

def shared : List Command :=
  match choose x s with
  | none => [.copy false]
  | some a => [.cell (request x s a ⟨0,x.game.moves_pos s a⟩)]

def menu (a : Player x) : List Command :=
  if x.game.moveCount s a = 1 then [.copy false]
  else literal (putHeader (x.game.moveCount s a) []) ++
    (List.finRange _).map fun i => .cell (request x s a i)

def commands :=
  literal (x.rows s).labels.toList ++ (shared x s ++
    (List.finRange x.players.val).flatMap (menu x s))

theorem shared_eq : (shared x s).flatMap bits =
    (Field.dest x.game.copies.length).list.bits (common x s) := by
  unfold shared common
  cases choose x s with
  | none => rfl
  | some a => simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,request_eq]

theorem menu_eq (a : Player x) : (menu x s a).flatMap bits =
    (Field.dest x.game.copies.length).list.list.bits (inlineMenu x s a) := by
  unfold menu inlineMenu
  split
  · rfl
  · rw [List.flatMap_append,literal_eq]
    change _ = putHeader ((List.finRange _).map (cell x s a)).length [] ++
      ((List.finRange _).map (cell x s a)).flatMap (Field.dest x.game.copies.length).list.bits
    simp only [List.length_map,List.length_finRange,List.flatMap_map,request_eq]

def wire := (field x.players.val x.atoms.val x.game.copies.length x.atoms.property).bits (entry x s)

theorem row_eq : (commands x s).flatMap bits = wire x s := by
  rw [commands,List.flatMap_append,literal_eq,List.flatMap_append,shared_eq,
    List.flatMap_assoc,wire,← build_eq]
  simp only [menu_eq]
  rfl

theorem row_halt :
    let cs := commands x s
    Local.after machine (2*steps cs) (Local.install (boot cs)) =
      Local.install (result (wire x s)) ∧
    ∀ t, Local.stopped machine (Local.after machine t (Local.install (boot cs))).phase =
      true ↔ 2*steps cs ≤ t :=
  physical _ _ (row_eq x s)

end ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
