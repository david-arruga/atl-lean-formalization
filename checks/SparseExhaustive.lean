import ATL.Complexity.SparseWork

/-! All two-state games with two players and binary actions.
Use direct truth-table tests, without the library predecessor or fixed
points. From outside a singleton goal there is only one state where a
play can wait, so the coalition must be able to force entry at once. -/
open ATL ATL.Complexity

def game (n : Nat) : FiniteCGS 2 2 0 where
  players_pos := by decide
  moveCount _ _ := 2
  moves_pos _ _ := by decide
  label _ i := Fin.elim0 i
  transition s j := if n.testBit (4*s.val+2*(j 0).val+(j 1).val) then 1 else 0

def wins (m : Nat) (a b c d : Bool) :=
  match m with
  | 0 => a && b && c && d
  | 1 => (a && b) || (c && d)
  | 2 => (a && c) || (b && d)
  | _ => a || b || c || d

def force (n m s : Nat) (P : Fin 2 → Bool) :=
  let v := fun i => P (if n.testBit (4*s+i) then 1 else 0)
  wins m (v 0) (v 1) (v 2) (v 3)

def main : IO Unit := do
  let mut bits := 0
  let mut yes := 0
  for n in [:256] do
    for m in [:4] do
      let a := fun i : Fin 2 => m.testBit i.val
      for t in [:4] do
        let T := fun s : Fin 2 => t.testBit s.val
        let X := SparseNext.region (game n) a T
        let G := SparseTemporal.safety (game n) a T
        for s in List.finRange 2 do
          let win := force n m s.val T
          unless X[s.val] == win && G[s.val] == (T s && win) do
            throw (IO.userError s!"X or G at {n} {m} {t} {s}")
          bits := bits+2
          yes := yes+X[s.val].toNat+G[s.val].toNat
        for p in [:4] do
          let P := fun s : Fin 2 => p.testBit s.val
          let U := SparseTemporal.untilRegion (game n) a T P
          for s in List.finRange 2 do
            unless U[s.val] == (T s || (P s && force n m s.val T)) do
              throw (IO.userError s!"U at {n} {m} {t} {p} {s}")
            bits := bits+1
            yes := yes+U[s.val].toNat
  IO.println s!"games=256 masks=4 bits={bits} yes={yes}"
