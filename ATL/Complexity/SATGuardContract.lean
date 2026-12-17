import ATL.Complexity.SATGuardMachine

/-! Connect the physical guard board to an active retained request.
The caller supplies the aligned mask, rank and profile tracks. -/
namespace ATL.Complexity.SATGuardContract
open Encoding SATGuardMachine SATGuardTape SATProfileGuard SATSlotCoverage
open SATRegisterAddress TypeElimination.Voting

theorem bound (b n : Nat) (le : n ≤ b) : cost b n ≤ 1000*(b+5)^4 := by
  have p : SATGuardLoop.charge n (SATGuardLogic.price n+digitCost b) (SATGuardLogic.price n)
      ≤ 300*(b+5)^3 := by
    have := SATRegisterClock.grow b 3 (by decide)
    unfold SATGuardLoop.charge SATGuardLogic.price digitCost; omega
  have t := Nat.mul_le_mul (by omega : n+1 ≤ b+5) p
  rw [Nat.mul_left_comm,← Nat.pow_succ'] at t
  change _ ≤ 300*(b+5)^4 at t
  have := SATRegisterClock.grow b 4 (by decide)
  unfold cost perScan SATGuardLoop.clock; omega

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "N" => (m+m+1)^x.players

def board (j : Index x) (i : Nat) :=
  state (ownerOf x.tree j) (SATProfileStrip.code (m+m) x.players i) m j.val 0

theorem call (pos : 0 < x.players) (j : Index x) (i : Nat) (l : Nat) (g sign : Bool)
    (addr : Address x j l g) :
    Runs (test sign) (board x j i)
      (guards x (SATProfileStrip.code (m+m) x.players i) g l sign) (1000*(B+5)^4) := by
  have parse := (SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩
  have hn : x.players ≤ B := by have := SATInput.size parse; omega
  have hm := Nat.le_of_lt (capacity x)
  have hc := SATProfileClock.space parse
  have len := SATProfileStrip.length (m+m) x.players i
  have ok := SATProfileStrip.fits (m+m) x.players i
  unfold guards
  simp only [SATRankIndex.index x l g addr.enabled j addr.key,SATVoteDecode.coal]
  cases sign
  · exact SATGuardLogic.raise (negative_call (ownerOf x.tree j) _ m j.val B len ok j.isLt hm hn hc)
      (bound B _ hn)
  · have h := positive_call (ownerOf x.tree j) _ m j.val B len ok j.isLt hm hn hc
    have t := bound B _ hn
    unfold cost at t
    exact SATGuardLogic.raise h (by omega)

theorem semantic (pos : 0 < x.players) (j : Index x) (i : Fin N) (l : Nat) (g sign : Bool)
    (addr : Address x j l g) :
    let d := MoveTable.profileOfIndex (k := m+m+1) (by omega) i
    let v := SATProfileDirect.direct (Nat.zero_lt_of_lt j.isLt) d
    ∃ t ≤ 1000*(B+5)^4, ∃ y,
      DecisionLink.Call (test sign).2 0 (board x j i.val) t y 0 (board x j i.val) ∧
      (y = true ↔ if sign then
        ∀ a : Fin x.players, (ownerOf x.tree j)[a.val] = true → v a = .inl j
        else negativeMatch (ownerOf x.tree) v j) := by
  obtain ⟨t,ht,p⟩ := call x pos j i.val l g sign addr
  rw [SATProfileStrip.profile (m+m) x.players i] at p
  have h := SATProfileGuard.correct x (Nat.zero_lt_of_lt j.isLt)
    (MoveTable.profileOfIndex (k := m+m+1) (by omega) i) g l addr.enabled j addr.key
  refine ⟨t,ht,_,p,?_⟩
  cases sign
  · exact h.2
  · exact h.1

end ATL.Complexity.SATGuardContract
