import ATL.Complexity.ATSQueryBound
import ATL.Complexity.ATSClauseCNFWriter
import ATL.Complexity.ATSClausePrint
import ATL.Complexity.ATSOracleInvoice

/-! MC-011. One predecessor request produces one concrete word
for a three-literal SAT oracle. Costs are for the deterministic
adapter, including writing the query and submitting it once.
No internal work of the external oracle is counted. -/
namespace ATL.Complexity.ATSService
open Encoding ATSClauses

abbrev Oracle := Word → Bool
def Exact (oracle : Oracle) := ∀ w, oracle w = true ↔ Binary.Yes w

/-- Cover reading the row and mask handles, forming the variable
count from the menus, recounting the dimensions of the intermediate
clause list at the call boundary, and exchanging a query for a bit. -/
def overhead {k p q : Nat} (r : Listed.Row k p q) (f : CNF.Form (ATSQuery.variables r)) :=
  16*k + 8*Listed.choices r.menus + 16*(f.length+CNF.occurrences f) + 32

variable (x : Listed.Source) (c : ATSOracle.Team x) (t : ATSOracle.Region x)
    (s : ATSOracle.Location x)

def form := ATSQuery.formula (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])

def request : Emit.Tape :=
  let r := x.rows s
  let f := ATSQuery.write r (fun a => c[a.val]) (fun i => t[i.val])
  let g := CNF.writer f.out
  let w := Binary.write g.out
  ⟨w.out,w.cost+g.cost+f.cost+overhead r f.out,
    Nat.le_trans w.paid (by omega)⟩

theorem request_word : (request x c t s).out =
    Binary.printForm (Binary.printed (CNF.translate (form x c t s))) := by
  simp only [request,CNF.writer_out,Binary.write_eq]
  exact congrArg (fun y => Binary.printForm (Binary.printed (CNF.translate y)))
    (ATSQuery.write_out (x.rows s) (fun a => c[a.val]) (fun i => t[i.val]))

theorem request_iff :
    Binary.Yes (request x c t s).out ↔ CNF.Sat (form x c t s) := by
  simp only [request,ATSQuery.write_out,Binary.write_correct,CNF.writer_correct,form]

def service (oracle : Oracle) (x : Listed.Source) : ATSOracle.Service x :=
  fun c t s =>
    let b := request x c t s
    (oracle b.out,b.cost)

theorem query_iff (oracle : Oracle) (h : Exact oracle) (x : Listed.Source)
    (c : ATSOracle.Team x) (t : ATSOracle.Region x) (s : ATSOracle.Location x) :
    ATSOracle.view x (service oracle x) c t s = true ↔
      CNF.Sat (ATSQuery.formula (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])) :=
  (h _).trans (request_iff x c t s)

theorem service_exact (oracle : Oracle) (h : Exact oracle) (x : Listed.Source)
    (ok : x.Valid) : ATSOracle.Exact x ok (ATSOracle.view x (service oracle x)) :=
  fun c t s => (query_iff oracle h x c t s).trans (ATSQuery.vector x ok c t s)

end ATL.Complexity.ATSService
