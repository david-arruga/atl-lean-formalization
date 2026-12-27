import ATL.Complexity.ATSPrintIndexLabels
import ATL.Encoding.ListedWire

/-! Framed retained data for an entire row or state directory.
A slot for each agent and a row for each state are present in
ordinal order. Their sizes are already given by the header fields,
so no additional agent or row count is emitted. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack Frame

def rowProgram := Prefix.adapt (wrap menus ports.up.up) ports.up.up.up
def rowPorts := Prefix.layer ports.up.up.up
def rowBase (N : Nat) :=
  Prefix.pair (ports.up.up.base (ports.up.base (ports.base (saved N)))) []

/-- Share the derived equality when nesting both directory layers. -/
instance rowTrackEq : DecidableEq (Prefix.Track (Track (Track (Track K)))) := inferInstance

def tableProgram := Prefix.adapt (wrap rowProgram rowPorts) rowPorts.up
def tablePorts := Prefix.layer rowPorts.up
def tableBase (N : Nat) := Prefix.pair (rowPorts.base (rowBase N)) []

def menuWidth (N r d : Nat) := d*(2*(r*(2*N+1))+1)
def rowWidth (k p N r d : Nat) := 2*p+1+k*(2*menuWidth N r d+1)
def rowTime (k p N r d : Nat) :=
  4*p+(k*(5*menuWidth N r d + menuTime N r d+6)+3)+k+4
def tableTime (k p N r d : Nat) :=
  N*(5*rowWidth k p N r d+rowTime k p N r d+6)+3+N+4
def tableWidth (k p N r d : Nat) := 1+N*(2*rowWidth k p N r d+1)

variable {k p N : Nat}

def Fits (x : Listed.Row k p N) (r d : Nat) :=
  ∀ a, (x.moves a).length ≤ d ∧ ∀ l ∈ x.moves a, l.length ≤ r

def rowInput (x : Listed.Row k p N) :=
  Prefix.input x.labels.toList (stream menuInput ((List.finRange k).map x.moves))

def tableInput (f : Fin N → Listed.Row k p N) :=
  Prefix.input [] (stream rowInput ((List.finRange N).map f))

variable (x : Listed.Row k p N) (f : Fin N → Listed.Row k p N) {r d : Nat}

theorem menu_bound (h : Fits x r d) (a : Fin k) :
    (menuInput (x.moves a)).length ≤ menuWidth N r d :=
  Nat.le_trans (menu_width _ r (h a).2) (Nat.mul_le_mul_right _ (h a).1)

theorem row_bound (h : Fits x r d) : (rowInput x).length ≤ rowWidth k p N r d := by
  rw [rowInput,Prefix.input_length,Vector.length_toList,rowWidth]
  apply Nat.add_le_add_left
  have b := stream_bound menuInput (menuWidth N r d) ((List.finRange k).map x.moves) (by
    intro l mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact menu_bound x h a)
  rwa [List.length_map,List.length_finRange] at b

theorem row (hp : 0 < p) (h : Fits x r d) :
    Writes rowProgram rowPorts (rowBase N) (rowInput x)
      ((Listed.Wire.row k p N hp).bits x) (rowTime k p N r d) := by
  have b := Frame.list menus ports.up.up (ports.up.base (ports.base (saved N)))
    menuInput (Listed.Field.dest N).list.list.bits (menuWidth N r d) (menuTime N r d)
    ((List.finRange k).map x.moves) (by
      intro l mem
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      exact menu_bound x h a) (by
      intro l mem
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      exact (menu _ r (h a).2).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h a).1) _))
  have t := Prefix.replace _ _ _ _ _ x.labels.toList _ _ b
  rw [List.length_map,List.length_finRange,List.flatMap_map,Vector.length_toList] at t
  exact t

theorem table_bound (h : ∀ i, Fits (f i) r d) :
    (tableInput f).length ≤ tableWidth k p N r d := by
  have b := stream_bound rowInput (rowWidth k p N r d) ((List.finRange N).map f) (by
    intro l mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact row_bound _ (h i))
  rw [List.length_map,List.length_finRange] at b
  rw [tableInput,Prefix.input_length,tableWidth]
  exact Nat.add_le_add_left b _

theorem table (hp : 0 < p) (h : ∀ i, Fits (f i) r d) :
    Writes tableProgram tablePorts (tableBase N) (tableInput f)
      (((Listed.Wire.row k p N hp).directory N).bits f) (tableTime k p N r d) := by
  have b := Frame.list rowProgram rowPorts (rowBase N) rowInput (Listed.Wire.row k p N hp).bits
    (rowWidth k p N r d) (rowTime k p N r d) ((List.finRange N).map f) (by
      intro l mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact row_bound _ (h i)) (by
      intro l mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact row _ hp (h i))
  have t := Prefix.replace _ _ _ _ _ [] _ _ b
  simp only [List.length_map,List.length_finRange,List.flatMap_map,
    List.length_nil,Nat.mul_zero,Nat.zero_add,List.nil_append] at t
  exact t

end ATL.Complexity.ATSPrintIndex
