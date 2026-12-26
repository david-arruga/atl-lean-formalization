import ATL.Complexity.ATSClauseCNFStream
import ATL.Complexity.ATSClauseCNFCorrect

/-! Materialize the three-literal array after one counting pass.
The exact indexed charge includes one unit for each reserved slot
and four further units for initialization, the two word additions
in the variable count and packaging the table. -/
namespace ATL.Complexity.ATSClauses.CNF
open Encoding.Guarded
variable {m : Nat} (f : Form m)

/-- The type transport uses the exact count from the first pass.
Only that computed count is needed at runtime. -/
def materialize : Bill (Buffer m (volume f)) :=
  let d := shape f
  let a := stream d.out.1 0 (Array.mkEmpty d.out.2) f
  have h : d.out.1 = volume f := congrArg Prod.fst (shape_spec f).1
  ⟨h ▸ a.out,d.cost + a.cost + d.out.2 + 4⟩

theorem materialized :
    (materialize f).out = (rows (volume f) 0 f).toArray := by
  have exact_buffer (d n : Nat) (h : d = volume f) :
      (h ▸ (stream d 0 (Array.mkEmpty n) f).out : Buffer m (volume f)) =
        (rows (volume f) 0 f).toArray := by
    subst d
    apply Array.toList_inj.mp
    rw [(stream_spec ..).1,Array.mkEmpty_eq,List.toList_toArray]
    rfl
  exact exact_buffer _ _ (congrArg Prod.fst (shape_spec f).1)

theorem materialized_size : (materialize f).out.size = count f := by
  rw [materialized,List.size_toArray,rows_length]
  rfl

def writer : Bill (Instance (variables f) (count f)) :=
  let a := materialize f
  have h : a.out.size = count f := materialized_size f
  ⟨⟨fun j => a.out[j.val]'(by rw [h]; exact j.isLt),Nat.succ_pos _⟩,a.cost⟩

theorem writer_out : (writer f).out = translate f := by
  simp only [writer,materialized,translate]

theorem writer_cost :
    (writer f).cost = 18*occurrences f + 30*f.length + 17 := by
  simp only [writer,materialize,(shape_spec f).1,(shape_spec f).2,
    (stream_spec ..).2,count,volume]
  omega

theorem writer_correct : Satisfiable (writer f).out ↔ Sat f := by
  rw [writer_out,correct]

end ATL.Complexity.ATSClauses.CNF
