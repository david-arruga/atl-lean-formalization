import ATL.Encoding.SignaturePlayers

namespace ATL.Checks.SignatureBoundary
open Encoding Encoding.Listed Signature

def lengths (n : Nat) :=
  (layer n).length == 2^n && (shorter n).length + 1 == 2^n &&
    (layer n).all (fun w => w.length == n) &&
    (shorter n).all (fun w => w.length < n)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all lengths

/-- All short words are interpreted as false vectors by raw. The
decoder below instead gives short codes to the first seven labels. -/
def shortCode (w : Word) : Word :=
  let n := (shorter 3).idxOf w
  if n < 7 then (layer 3)[n]?.getD [] else w

def hard (w : Word) := !(shorter 3).any (fun u => shortCode u == w)

/-- info: [[true, true, true]] -/
#guard_msgs in
#eval (layer 3).filter hard

def compare (n : Nat) :=
  let q : Block.Positive := ⟨n+1,Nat.succ_pos _⟩
  let p : Block.Positive := ⟨3,by decide⟩
  (layer 3).all fun w =>
    let v := raw p w
    let x := listed q p v
    v.toList == w && x.reports.all Row.Report.ok &&
      x.memberships == n+1 &&
      (Forward.Bare.attach (game q p v)).game.transitionCount == n+1

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all compare

end ATL.Checks.SignatureBoundary
