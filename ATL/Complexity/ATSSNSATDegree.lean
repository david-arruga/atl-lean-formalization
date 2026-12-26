import ATL.Complexity.ATSSNSATTransfer
import ATL.Complexity.ATSSNSATInputPrefix

/-! Each layer really contains n triples. Its encoded cost pays
for the product n*p, so the state count is linear in source bits.
Keep the actual destination width before taking a polynomial bound. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding

theorem states_bound {w : Word} {d : Data} (h : (parse w).out = some d) :
    (8*d.n+3)*d.p ≤ 3*w.length := by
  have := minimum h
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

def overhead (L : Nat) :=
  126*L+86+8+fallback.cost+16*(14+L*(42+3*L))+6*L+18*(3*L)+80

def limit (L b : Nat) := overhead L + 2*Emit.tableCost L L (3*L) b

theorem fine (w : Word) :
    (translate w).cost ≤ limit w.length (indexWidth (3*w.length)) := by
  have a := parse_linear w
  dsimp only [translate,ATSClauses.Emit.extra,limit,overhead]
  cases e : (parse w).out with
  | none => dsimp only; omega
  | some d =>
    have q := states_bound e
    have r := minimum e
    have b : indexWidth ((8*d.n+3)*d.p) ≤ indexWidth (3*w.length) :=
      (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,Nat.le_trans q (indexWidth_fits _)⟩
    have v := Emit.rows_cost d.game (k:=w.length) (d:=w.length)
      (by omega) (by omega) q b
    have t : d.p * (42+3*(d.m+d.p+1)) ≤ w.length * (42+3*w.length) :=
      Nat.mul_le_mul (by omega) (by omega)
    let i : Fin d.p := ⟨d.p-1,by have := d.positive; omega⟩
    have j := ATSClauses.Emit.join_bound _ (question d.m d.p d.p) v (Nat.le_refl _)
    have k := ATSClauses.Emit.join_bound (address d.n i) _ (Nat.le_refl _) j
    have o := ATSClauses.Emit.join_bound (ATSClauses.Emit.unary ((8*d.n+3)*d.p))
      _ (Nat.le_refl _) k
    have u := ATSClauses.Emit.join_bound (ATSClauses.Emit.unary 2) _ (Nat.le_refl _) o
    have p := ATSClauses.Emit.join_bound (ATSClauses.Emit.unary (d.m+d.p+1))
      _ (Nat.le_refl _) u
    have l := Nat.log2_le_self ((8*d.n+3)*d.p-1)
    dsimp only [write,writeAt,address,ATSClauses.Emit.unary,question]
    dsimp only [address,ATSClauses.Emit.unary,question,i] at p
    have z : indexWidth ((8*d.n+3)*d.p) ≤ ((8*d.n+3)*d.p)+1 := by
      unfold indexWidth
      omega
    omega

end ATL.Complexity.ATSSNSAT.Input
