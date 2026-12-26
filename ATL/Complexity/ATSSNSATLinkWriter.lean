import ATL.Complexity.ATSSNSATLinkStore
import ATL.Complexity.ATSRecountCNF

/-! Indexed construction from the common CNF and a two-by-p slot
directory. The charge includes recomputing CNF dimensions at the
adapter boundary, independently of the writer's own counting pass.
Neither construction reads a single SNSAT answer. -/
namespace ATL.Complexity.ATSSNSAT.Link
open ATSClauses Encoding.Guarded
variable {m p : Nat} (f : CNF.Form m) (slot : Bool → Fin p → Fin m)

/-- Compact indexed view. Keep the writer's array and the supplied
slot handles. Reserve sixteen units for scalar arithmetic and
packaging. Reading a literal in this representation also requires
the constant arithmetic in locate and fetch. -/
def view : Bill (ATSSNSAT.Instance (CNF.variables f) (CNF.count f+3*p) p) :=
  let w := CNF.writer f
  ⟨join w.out (fun b t => CNF.input (CNF.volume f) (slot b t)),
    w.cost + ATSRecount.dimensionsFee f + 16⟩

theorem view_out : (view f slot).out = game f slot := rfl

theorem view_cost :
    (view f slot).cost = 24*CNF.occurrences f + 59*f.length + 63 := by
  simp only [view,CNF.writer_cost,ATSRecount.dimensions_eq]
  omega

theorem view_bound (B : Nat) (hc : CNF.count f ≤ B) :
    (view f slot).cost ≤ 30*B + 33 := by
  rw [view_cost]
  have := (CNF.counts f).2
  omega

/-- Each packed triple receives 96 operations covering iteration,
indexing, arithmetic, at most three slot or writer reads, dispatch,
literal tests, pair construction and array allocation and writes.
Each control directory receives another ten operations for setup.
The constant covers the outer allocations and packaging. -/
def storeCost (n p : Nat) := 96*n + p*(96*(3*p)+10) + 32

def prepare : Bill (ATSSNSAT.Instance (CNF.variables f) (CNF.count f+3*p) p) :=
  let w := CNF.writer f
  ⟨stored w.out (fun b t => CNF.input (CNF.volume f) (slot b t)),
    w.cost + ATSRecount.dimensionsFee f + 16 + storeCost (CNF.count f) p⟩

theorem prepare_out : (prepare f slot).out = game f slot := by
  unfold prepare game
  exact stored_eq _ _

theorem prepare_cost :
    (prepare f slot).cost =
      24*CNF.occurrences f + 59*f.length + 63 + storeCost (CNF.count f) p := by
  exact congrArg (· + storeCost (CNF.count f) p) (view_cost f slot)

theorem prepare_bound (B : Nat) (hc : CNF.count f ≤ B) (hp : p ≤ B) :
    (prepare f slot).cost ≤ 1000*(B+1)^2 := by
  have a := view_bound f slot B hc
  rw [view_cost] at a
  have b := Nat.mul_le_mul hp hp
  rw [prepare_cost,storeCost,Nat.mul_add p,← Nat.mul_assoc 96,
    Nat.mul_left_comm p,Nat.pow_two,Nat.add_mul (B) 1,Nat.mul_add B]
  omega

end ATL.Complexity.ATSSNSAT.Link
