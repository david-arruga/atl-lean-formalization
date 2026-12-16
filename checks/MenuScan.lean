import ATL.Complexity.MenuTraffic

/-! Inspect every row with up to six players and radices from one
to three, including zero players at the instruction interface. -/
open ATL.Complexity

private def junk : MenuBanks.Table := fun s =>
  ⟨37+s,fun j => 500+s+j,fun j => 800+s+j⟩

private def trial (k n : Nat) : IO Nat := do
  let radix := fun i => (n / 3^i)%3+1
  let menus := Vector.ofFn fun i : Fin k => (⟨radix i.val,by unfold radix; omega⟩ : ATL.Encoding.Block.Positive)
  let volume := ((List.range k).map radix).prod
  let d : SharedTable.Dense k 1 0 :=
    ⟨#v[menus],#v[#v[]],#v[Array.replicate volume 0]⟩
  let live := (List.range k).reverse.filter fun i => 1 < radix i
  let z := MenuCode.start d 0 7 (junk 0)
  let time := 4*k+3*live.length+4
  let mut v := z
  let mut reads := 0
  let mut stores := 0
  let mut lengths := 0
  for _ in [:time] do
    if MenuCode.cpu.halt v then throw (IO.userError "early stop")
    match MenuCode.code v.pc with
    | .load _ .link _ _ =>
      unless v.f.i+reads+1 == k do throw (IO.userError "menu address")
      reads := reads+1
    | .load _ .item _ _ => lengths := lengths+1
    | .save _ _ _ _ => stores := stores+1
    | _ => pure ()
    v := MenuCode.cpu.tick v
  unless MenuCode.cpu.halt v && reads == k && stores == 2*live.length &&
      lengths == 1 && v.f.v == volume+7 && v.f.h == 1 && v.f.j == live.length do
    throw (IO.userError "registers or transfers")
  let some cache := MenuCache.build d junk | throw (IO.userError "timeout")
  unless cache.volume == volume && (cache.rows 0).size == live.length &&
      MenuMeter.buildTime d junk == time+3 do throw (IO.userError "setup")
  for j in [:k+3] do
    let r := cache.rows 0
    let old := junk 0
    let expect := match live[j]? with
      | some i => (i,radix i)
      | none => (old.player j,old.radix j)
    unless (r.player j,r.radix j) == expect && (v.m.rows.head j,v.m.rows.degree j) == expect &&
        (cache.rows 1).player j == (junk 1).player j && (cache.rows 1).radix j == (junk 1).radix j do
      throw (IO.userError s!"cell {k} {n} {j}")
  return stores

def main : IO Unit := do
  let mut rows := 0
  let mut reads := 0
  let mut stores := 0
  for k in [:7] do
    for n in [:3^k] do
      stores := stores+(← trial k n)
      reads := reads+k
      rows := rows+1
  IO.println s!"rows={rows} reads={reads} stores={stores}"
