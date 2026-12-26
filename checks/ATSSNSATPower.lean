import ATL.Complexity.ATSSNSATPowerInput

namespace ATL.Complexity.ATSSNSAT.Power.Tests

private def small : Instance 3 2 2 where
  clause r j i := if r.val = 0 then (.inl i,j == 0) else (.inr 0,true)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      omega
  positive := by decide

private def data : Input.Data := ⟨3,2,2,small,by decide⟩
private def fits (B : Nat) := decide (bound B B B ≤ 2000000*(B+1)^8)

#guard (List.range 128).all fits
#guard fits 1000000
#guard (write small (by decide)).cost ≤ 2000000*4^8
#guard (write small (by decide)).out.length ≤ (write small (by decide)).cost
#guard (Input.encode data).length == 52
#guard (Input.encode data).length ≤ 12*4^3

example {m n p : Nat} (x : Instance m n p) (h : 0 < p) (c L : Nat)
    (hm : m ≤ c*(L+1)^2) (hn : n ≤ c*(L+1)^2) (hp : p ≤ c*(L+1)^2) :
    (write x h).cost ≤ 2000000*(c+1)^8*(L+1)^16 :=
  scaled x h c L 2 hm hn hp

example (x : Input.Data) (c L : Nat)
    (hm : x.m ≤ c*(L+1)^2) (hn : x.n ≤ c*(L+1)^2) (hp : x.p ≤ c*(L+1)^2) :
    (Input.encode x).length ≤ 12*(c+1)^3*(L+1)^6 :=
  encoded_scaled x c L 2 hm hn hp

end ATL.Complexity.ATSSNSAT.Power.Tests
