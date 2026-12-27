import ATL.Complexity.ATSPrintIndexFragments
import ATL.Complexity.ATSClauseEmit
import ATL.Complexity.ATSSNSATReduction

/-! The two query writers agree on every bit with the indexed
constructions. In the sequential case the formulas are nested at
the far right, so a new layer can be prepended without copying the
previous result or reading any answers. -/
namespace ATL.Complexity.ATSPrintIndex.Syntax
open Encoding ATSStack Frame

def layer (k : Nat) :=
  bits .a ++ (unary k ++ (bits .b ++ (unary k ++ (bits .c ++ (unary k ++ bits .d)))))

theorem layer_eq (m p d : Nat) :
    putTree (ATSSNSAT.query m p (d+1)) [] =
      layer (m+p) ++ putTree (ATSSNSAT.query m p d) [] := by
  rw [ATSSNSAT.query]
  simp only [putTree,ATSSNSAT.team_list,ATSSNSAT.full_list,layer,unary,List.append_assoc]
  rfl

theorem clause_eq (m : Nat) :
    (ATSClauses.Emit.query m).out = bits .start ++ (unary m ++ bits .atom) := by
  simp [ATSClauses.Emit.query,ATSClauses.players,bits,atom,unary,Function.comp_def,List.map_const']

theorem clause (m : Nat) :
    Writes (printer false) syntaxPorts (syntaxBase m) (unary 0)
      (ATSClauses.Emit.query m).out (2*m+44) := by
  intro t
  refine ⟨.done,rfl,?_⟩
  rw [cell_load,cell_load,clause_eq,List.append_assoc,List.append_assoc]
  have x := fragment false m 0 0 t .atom
  have y := masked false m 0 0 (bits .atom ++ t) .start
  exact (x.trans y).mono (by omega)

local notation "go" => Program.Path (printer true)

theorem restore (k d v : Nat) (w : Word) :
    go (cell .restore k 0 d v w) (v+1) (cell .done k 0 (d+v) 0 w) := by
  induction v generalizing d with
  | zero => exact one rfl (by intro j; cases j <;> rfl)
  | succ v ih =>
    have p : go (cell .restore k 0 d (v+1) w) 1 (cell .restore k 0 (d+1) v w) :=
      one rfl (by intro j; cases j <;> rfl)
    rw [show d+v.succ = (d+1)+v by omega]
    exact (p.trans (ih _)).mono (by omega)

theorem emit_layer (k d v : Nat) (w : Word) :
    go (cell .loop k 0 (d+1) v w) (6*k+91) (cell .loop k 0 d (v+1) (layer k ++ w)) := by
  have h : go (cell .loop k 0 (d+1) v w) 1 (cell (send .d) k 0 d (v+1) w) :=
    one rfl (by intro j; cases j <;> rfl)
  have a := h.trans (fragment true k d (v+1) w .d)
  have b := a.trans (masked true k d (v+1) (bits .d ++ w) .c)
  have c := b.trans (masked true k d (v+1) _ .b)
  have t := c.trans (masked true k d (v+1) _ .a)
  simp only [layer,List.append_assoc]
  exact t.mono (by omega)

theorem layers (m p n v d : Nat) (w : Word) :
    go (cell .loop (m+p) 0 n v (putTree (ATSSNSAT.query m p d) [] ++ w))
      (n*(6*(m+p)+91))
      (cell .loop (m+p) 0 0 (n+v) (putTree (ATSSNSAT.query m p (d+n)) [] ++ w)) := by
  induction n generalizing v d with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    exact .refl _
  | succ n ih =>
    have h := emit_layer (m+p) n v (putTree (ATSSNSAT.query m p d) [] ++ w)
    have j := ih (v+1) (d+1)
    rw [layer_eq,List.append_assoc] at j
    rw [show d+n.succ = d+1+n by omega,show n.succ+v = n+(v+1) by omega,Nat.succ_mul n]
    exact (h.trans j).mono (by omega)

def time (k d : Nat) := d*(6*k+91)+d+23

theorem sequential (m p d : Nat) :
    Writes (printer true) syntaxPorts (syntaxBase (m+p)) (unary d)
      (ATSSNSAT.question m p d).out (time (m+p) d) := by
  intro w
  refine ⟨.done,rfl,?_⟩
  rw [cell_load,cell_load,ATSSNSAT.question_eq]
  have h := fragment true (m+p) d 0 w .base
  have j := layers m p d 0 0 w
  rw [Nat.zero_add] at j
  have a : ∀ t, go (cell .loop (m+p) 0 0 d t) 1 (cell .restore (m+p) 0 0 d t) :=
    fun t => one rfl (by intro l; cases l <;> rfl)
  have b := restore (m+p) 0 d (putTree (ATSSNSAT.query m p d) [] ++ w)
  rw [Nat.zero_add] at b
  exact (((h.trans j).trans (a _)).trans b).mono (by unfold time; omega)

end ATL.Complexity.ATSPrintIndex.Syntax
