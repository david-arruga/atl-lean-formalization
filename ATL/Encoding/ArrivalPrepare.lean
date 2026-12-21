import ATL.Encoding.ArrivalCut

/-! Validated second pass with reusable profiles. -/
namespace ATL.Encoding.Listed.Forward.Generate
open Slices Block

structure Ready where
  players : Positive
  atoms : Positive
  keys : Positive
  start : Fin keys.val
  batches : List (Prepared players.val atoms.val)
  query : Word

def ready (y : Input) : Ready :=
  ⟨y.players,y.atoms,y.keys,y.start,y.rows.map prepare,y.query⟩

def read (w : Word) : Option Ready := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rs,e) ← rows k.val p.val q.val q.val d
  some ⟨k,p,q,s,rs,e⟩

theorem read_eq (x : GameInput) : read (encodeGame x) = some (ready (view x)) := by
  have h := rows_eq ((List.finRange x.states.val).map x.rows) (putTree x.formula [])
  rw [List.length_map,List.length_finRange,List.flatMap_map,List.map_map] at h
  simp only [read,encodeGame,roundTrip,bind,Option.bind_some,seq_bits,rowBlock]
  rw [h]
  simp only [Option.bind_some,List.map_map,Function.comp_def,ready,view,parts]

def parse (w : Word) := if GameCost.answer (GameCost.scan w) then read w else none

theorem parse_eq (w : Word) : parse w = (Slices.parse w).map ready := by
  rw [parse,(GameCost.validation w).1,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact read_eq x

def capacity (y : Ready) : Positive :=
  ⟨y.keys.val + (y.batches.map fun t => t.layer.words.length).sum,
    Nat.add_pos_left y.keys.property _⟩

theorem capacity_eq (y : Input) : capacity (ready y) = Slices.capacity y := by
  apply Subtype.ext
  simp only [capacity,ready,prepare,List.map_map,Function.comp_def,length,Slices.capacity]

end ATL.Encoding.Listed.Forward.Generate
