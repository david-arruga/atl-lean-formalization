import ATL.Encoding.ArrivalHeadProbe

namespace ATL.Checks.ArrivalHead
open Encoding Encoding.Listed Encoding.Listed.Forward Head

def seed : Sink := ⟨[true,false,true],2⟩

def exactRun (xs : List Tags.Item) (a i w : Nat) (expected : List Word) :=
  let cache := Tape.stream xs
  let s := init a i w cache seed
  let n := time a i xs
  let t := run n s
  !finished (run (n-1) s) && t == State.done cache (start a i) w (collect expected seed) &&
    n ≤ 5*Tape.passed xs + 2 && step t == t

def trial (x y a i : Nat) :=
  let ts := [[false,false],[false,true],[true,false],[true,true]]
  let js := [[x,y],[y,x],[0,x],[y,0]]
  let pairs := js.zip ts
  let xs := pairs.map fun p => (ActionBits.pack p.1,p.2)
  let want := (pairs.filter fun p => p.1[a]? == some i).map Prod.snd
  exactRun xs a i 2 want

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun x => (List.range 8).all fun y =>
  (List.range 3).all fun a => (List.range 10).all fun i => trial x y a i

/-- info: true -/
#guard_msgs in
#eval exactRun [] 4 7 0 [] && exactRun [([],[]),([false],[])] 0 0 0 [[]] &&
  exactRun [([true],[true]),([true,false],[false])] 0 1 1 [[false]]

/-- The last tag is all ones. The next identifier needs another digit. -/
def boundary (j : Nat) :=
  let w := j+2
  let u := 2^w
  let ps := (List.range 4).map fun i => ActionBits.pack [0,i]
  let xs := (Tags.mark u (Wire.Pull.Header.build (u-4)) ps).1
  exactRun xs 1 3 w [List.replicate w true] && exactRun xs 1 4 w [] &&
    exactRun xs 0 0 w (xs.map Prod.snd)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all boundary

end ATL.Checks.ArrivalHead
