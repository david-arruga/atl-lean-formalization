import ATL.Encoding.ArrivalTicketDriver

/-! Validation still precedes all calls. The second pass uses the
slice reader with explicit products to cut the destination fields.
Profile enumeration is confined to the local generator. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Wire.Pull.Header Slices

def assemble (N : Nat) (y : Input) : Option Word :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let before := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows
  (drive N u.val (Tags.field u.val (build y.keys.val)) y.rows []).map fun d =>
    before ++ d.reverse ++ y.query

def writeWord (w : Word) := (Slices.parse w).bind (assemble w.length)

theorem start (x : GameInput) : x.states.val < (capacity (view x)).val := by
  have n : (parts x).length > 0 := by simpa [parts] using x.states.property
  change x.states.val < x.states.val + Tags.volume (parts x)
  apply Nat.lt_add_of_pos_right
  cases e : parts x with
  | nil => rw [e] at n; contradiction
  | cons r rs => exact Nat.add_pos_left (entries_pos r.menus) _

theorem drive_valid (x : GameInput) :
    let u := (capacity (view x)).val
    drive (encodeGame x).length u (Tags.field u (build x.states.val)) (parts x) [] =
      Stack.drive u (build x.states.val) ((parts x).map Generate.prepare) [] := by
  apply drive_eq _ _ _ _ _ _ (initial (start x)) (Nat.le_refl _) _ (aggregate x)
  intro r h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact Layer.single x s

theorem assemble_eq (x : GameInput) :
    assemble (encodeGame x).length (view x) = Stack.assemble (Generate.ready (view x)) := by
  let y := view x
  have e : (y.rows.map Generate.prepare).map Generate.Prepared.row = y.rows := by
    simp [Function.comp_def,Generate.prepare]
  have aux (u : Block.Positive) (h : u = capacity y) (i : Fin u.val)
      (g : i.val = y.start.val) :
      assemble (encodeGame x).length y =
        (Stack.drive u.val (build y.keys.val) (y.rows.map Generate.prepare) []).map
          fun d => Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
            Field.positive.bits u ++ Field.positive.bits y.keys ++
            (Field.dest u.val).bits i ++ references y.keys.val
              ((y.rows.map Generate.prepare).map Generate.Prepared.row) ++ d.reverse ++ y.query := by
    subst u
    have eq : i = ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩ :=
      Fin.ext g
    rw [eq,e]
    have f := drive_valid x
    simp only [view] at f
    simp only [assemble,y,view,f]
  exact aux _ (Generate.capacity_eq y) _ rfl

theorem same (w : Word) : writeWord w = Stack.write w := by
  rw [writeWord,Stack.write,Generate.parse_eq,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact assemble_eq x

end ATL.Encoding.Listed.Forward.Ticket
