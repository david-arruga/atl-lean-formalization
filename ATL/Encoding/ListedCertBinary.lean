import ATL.Encoding.ListedCertWord
import ATL.Encoding.ListedCertCost

/-! MC-011. The verifier takes arbitrary Boolean lists. It rejects
illegal guesses, including syntax errors and out-of-range positions.
The additional factor k+1 covers positional access to the decoded
list. No precomputed index into the certificate is assumed. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable {k p q : Nat}

def pack (w : Fin k → Nat) := (List.finRange k).map w
def fetch (xs : List Nat) (i : Fin k) := xs[i.val]?.getD 0

theorem fetch_pack (w : Fin k → Nat) : (fetch (pack w) : Fin k → Nat) = w := by
  funext i
  simp [fetch,pack]

theorem pack_fetch (xs : List Nat) (l : xs.length = k) :
    pack (fetch (k:=k) xs) = xs := by
  apply List.ext_getElem
  · simp [pack,l]
  · intro j a b
    simp [pack,fetch,List.getElem?_eq_getElem b]

theorem bits_length (w : Fin k → Nat) :
    (bits (pack w)).length = sum (fun i => w i+1) := by
  simp only [pack,sum]
  induction List.finRange k with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,bits,List.length_append,List.length_replicate,List.length_cons,
      ih,List.sum_cons]
    omega

variable (r : Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) (z : Word)

def check : Bill Bool :=
  let d := parse k z
  match d.out with
  | none => ⟨false,d.cost+2⟩
  | some xs =>
    let b := verify r c u (fetch xs)
    ⟨b.out,d.cost+2+(k+1)*b.cost⟩

theorem check_iff : (check r c u z).out = true ↔
    ∃ w, z = bits (pack w) ∧ (verify r c u w).out = true := by
  constructor
  · intro h
    simp only [check] at h
    split at h
    · contradiction
    · rename_i xs e
      obtain ⟨l,g⟩ := (parse_iff _ _ _).mp e
      exact ⟨fetch xs,by rw [pack_fetch xs l]; exact g,h⟩
  · rintro ⟨w,rfl,h⟩
    have d := (parse_iff k (bits (pack w)) (pack w)).mpr ⟨by simp [pack],rfl⟩
    simp only [check,d,fetch_pack,h]

theorem short (h : (check r c u z).out = true) : z.length ≤ choices r.menus := by
  obtain ⟨w,rfl,e⟩ := (check_iff _ _ _ _).mp h
  rw [bits_length]
  exact GameBounds.sum_mono _ _ _ ((accepted _ _ _ _).mp e).1

theorem check_cost (ok : r.Valid) :
    (check r c u z).cost ≤
      5*z.length+6*k+5+(k+1)*((18*r.weight+13)*q+13*r.weight+7) := by
  have t := parse_cost k z
  simp only [check]
  split
  · dsimp only; omega
  · rename_i xs _
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (cost _ _ _ _ ok))

variable (x : Source) (ok : x.Valid) (s : Fin x.states.val)
    (mask : Fin x.players.val → Bool) (target : Fin x.states.val → Bool)

theorem binary :
    (x.system ok).toModel.cpre (fun a => mask a = true) (fun t => target t = true) s ↔
      ∃ z : Word, z.length ≤ (x.rows s).weight ∧
        (check (x.rows s) mask target z).out = true := by
  rw [← correct]
  constructor
  · rintro ⟨w,h⟩
    have b := (check_iff (x.rows s) mask target (bits (pack w))).mpr ⟨w,rfl,h⟩
    exact ⟨_,Nat.le_trans (short _ _ _ _ b) ((x.rows s).choices_le (ok s)),b⟩
  · rintro ⟨z,_,e⟩
    obtain ⟨w,_,v⟩ := (check_iff _ _ _ _).mp e
    exact ⟨w,v⟩

end ATL.Encoding.Listed.Certificate
