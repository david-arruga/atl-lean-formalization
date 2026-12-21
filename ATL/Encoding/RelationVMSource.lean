import ATL.Encoding.RelationVMTime
import ATL.Encoding.RelationConsumerSpec

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck Forward

variable {k p : Block.Positive} {q : Nat}

theorem sidePos (G : FiniteCGS k.val q p.val) (mask : Fin k.val → Bool) (s : Fin q) :
    0 < (G.sideProfiles mask s).length := by
  obtain ⟨j,h,_⟩ := G.side_covers mask s (fun a => ⟨0,G.moves_pos s a⟩)
  exact List.length_pos_of_mem h

theorem menuBound (X : Board k p q) (mask : Fin k.val → Bool) (s : Fin q) (B : Nat)
    (h : entries (X.rows s).menus ≤ B) :
    Fits ((table X mask).menu s) B := by
  let G : FiniteCGS k.val q p.val := (source X).target.game
  let other := fun a => !(mask a)
  have size : (G.sideProfiles mask s).length * (G.sideProfiles other s).length ≤ B := by
    unfold other
    rw [G.side_length,G.side_length,FiniteCGS.product_split]
    exact Nat.le_trans (Nat.le_of_eq (GameBounds.product_eq (X.rows s).menus)) h
  have a := Nat.le_trans (Nat.le_mul_of_pos_right _ (sidePos G other s)) size
  have b := Nat.le_trans (Nat.le_mul_of_pos_left _ (sidePos G mask s)) size
  have eq : (table X mask).menu s = proposals G mask s := by
    simp only [table,Table.menu,prepare,Vector.getElem_ofFn]
    rfl
  rw [eq,proposals]
  unfold Fits
  rw [List.length_map]
  refine ⟨a,?_⟩
  intro x hx
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
  rw [successors,List.length_map]
  exact b

def scale (K B : Nat) := B+B^K

theorem fitsMenu (X : Board k p q) (mask : Fin k.val → Bool) (K B : Nat)
    (a : k.val ≤ K) (h : Relation.Fits X B) (s : Fin q) :
    Fits ((table X mask).menu s) (scale K B) := by
  have b : 0 < B := Nat.lt_of_lt_of_le k.property h.players
  exact menuBound X mask s _ (Nat.le_trans (row_le X s _ h.menus)
    (Nat.le_trans (Nat.pow_le_pow_right b a) (Nat.le_add_left ..)))

variable (z : Instance) (back : Bool)

def code := program (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point
def steps := time (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point
def decision := answer (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point

theorem sizes (K : Nat) (cap : z.left.players.val ≤ K) :
    (code z back).length ≤ steps z back ∧ steps z back ≤ budget (scale K (pair.bits z).length) := by
  obtain ⟨a,b⟩ := both z
  have len : (pair.bits z).length ≤ scale K (pair.bits z).length := Nat.le_add_right ..
  exact ⟨programSize ..,upper _ _ _ (Nat.le_trans a.states len) (Nat.le_trans b.states len)
    (Nat.le_trans a.atoms len) (fitsMenu _ _ _ _ cap a) (fitsMenu _ _ _ _ cap b) _ _⟩

theorem semantic (ok : legal z) : decision z back = true ↔ Related z back ok :=
  (returns (lhs z) (rhs z) (selected z) back ok.1 ok.2 true).symm.trans
    (Relation.correct _ _ _ _ ok.1 ok.2)

def installed (w : Word) := Local.install (ready w [] [] [])

/-- Starts with the generated program on one tape and all other tapes
blank. The cost of generating that program is a separate obligation. -/
theorem evaluation (K : Nat) (cap : z.left.players.val ≤ K) (ok : legal z) :
    let a := installed (code z back)
    let T := 2*steps z back
    T ≤ 2*budget (scale K (pair.bits z).length) ∧
    (∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ T ≤ n) ∧
    (Local.after prog T a).tapes.bits = Physical.place [decision z back] ∧
    (decision z back = true ↔ Related z back ok) := by
  have h := physical (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point
  exact ⟨Nat.mul_le_mul_left _ (sizes z back K cap).2,h.2.1,h.2.2,semantic z back ok⟩

end ATL.Encoding.Listed.Relation.VM
