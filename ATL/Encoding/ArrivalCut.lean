import ATL.Encoding.ArrivalGenerate

/-! Consume one destination field for each generated word. No product
of menu sizes is computed in this pass. The validator runs first. -/
namespace ATL.Encoding.Listed.Forward.Generate
open Slices Block
variable {k p q : Nat}

def cut (w : Nat) : List Word → Word → Word × Word
  | [],u => ([],u)
  | _::ws,u =>
    let t := cut w ws (u.drop w)
    (u.take w ++ t.1,t.2)

theorem cut_eq (w : Nat) (ws : List Word) (u : Word) :
    cut w ws u = (u.take (ws.length*w),u.drop (ws.length*w)) := by
  induction ws generalizing u with
  | nil => simp [cut]
  | cons v ws ih =>
    rw [cut,ih,List.length_cons,Nat.succ_mul,Nat.add_comm _ w,List.drop_drop,
      List.take_add]

structure Prepared (k p : Nat) where
  row : Part k p
  layer : Layer

def prepare (r : Part k p) : Prepared k p := ⟨r,produce r.menus⟩

def row (k p q : Nat) (w : Word) : Option (Prepared k p × Word) := do
  let (v,t) ← readMask p w
  let (d,u) ← (positive.seq k).read t
  let l := produce d
  let f := cut (indexWidth q) l.words u
  some (⟨⟨v,d,f.1⟩,l⟩,f.2)

theorem row_eq (r : GameRow k p q) (w : Word) :
    row k p q (r.bits ++ w) = some (prepare (strip r),w) := by
  simp only [row,GameRow.bits,List.append_assoc,readMask_append,roundTrip,bind,
    Option.bind_some,cut_eq,length,← tableBlock_length r.menus r.next,List.take_left,
    List.drop_left,prepare,strip]

def rows (k p q : Nat) : Nat → Word → Option (List (Prepared k p) × Word)
  | 0,w => some ([],w)
  | n+1,w => do
    let (a,t) ← row k p q w
    let (as,u) ← rows k p q n t
    some (a::as,u)

theorem rows_eq (rs : List (GameRow k p q)) (w : Word) :
    rows k p q rs.length (rs.flatMap GameRow.bits ++ w) =
      some ((rs.map strip).map prepare,w) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,rows,row_eq,ih,
      bind,Option.bind_some,List.map_cons]

end ATL.Encoding.Listed.Forward.Generate
