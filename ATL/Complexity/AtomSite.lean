import ATL.Complexity.TagSpan

/-! Inspect a genuine atom in the indexed program. These results also
cover a final instruction with no following tag. -/
namespace ATL.Complexity.AtomSite
open Encoding Instructions ProgramIndex AtomRegister LabelControl

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val)
def Here := j ∈ startsAt x ∧
  ∃ r, (encodeGame x).drop j = put (Op.atom (k := x.players.val) a) r

def codeword {p : Nat} (a : Fin p) := (putIndex a []).reverse

theorem size {p : Nat} (a : Fin p) : (codeword a).length = indexWidth p := by
  simp [codeword,putIndex_length]

theorem number {p : Nat} (a : Fin p) : BinaryCounter.value (codeword a) = a.val :=
  (lowValue _).trans (IndexOrder.index a)

theorem span (h : Here x j a) :
    TagSpan.Bounds (startsAt x) (encodeGame x).length j (3+indexWidth x.atoms.val) := by
  obtain ⟨m,r,e⟩ := h
  simpa [put,putIndex_length,Nat.add_comm,← Nat.add_assoc] using TagSpan.indexed x j _ r m e

theorem ordinary (i : Nat) (b : Bool) (no : i ∉ startsAt x)
    (e : (encodeGame x)[i]? = some b) : result x i = .input b := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp e
  obtain ⟨m,v,r⟩ := ReturnMark.valid x i (by omega) (by omega)
  have f : (BitTrack.read (result x i)).1 = false := by
    apply Bool.eq_false_iff.mpr
    simp [ProgramMarks.marked_iff]; grind
  have g := ProgramMarks.unchanged x i
  rw [r,BitTrack.unpack] at f g
  rw [Machine.initialTape,if_neg (by omega),Int.toNat_natCast,e] at g
  rw [r,show m = false from f,show v = b by simpa using g]; rfl

theorem plain (h : Here x j a) (d : Nat) (l : 0 < d) (u : d < 3+indexWidth x.atoms.val)
    (b : Bool) (e : (put (Op.atom (k := x.players.val) a) [])[d]? = some b) :
    result x (j+d : Nat) = .input b := by
  have bound := span x j a h
  obtain ⟨_,r,eq⟩ := h
  apply ordinary
  · intro m
    have := bound.2.2 _ m (by omega)
    omega
  · rw [← List.getElem?_drop,eq,OpPositions.append _ r,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
    exact e

theorem tag (h : Here x j a) :
    result x (j+1 : Nat) = .input false ∧ result x (j+2 : Nat) = .input false :=
  ⟨plain x j a h 1 (by omega) (by omega) _ rfl,plain x j a h 2 (by omega) (by omega) _ rfl⟩

theorem digitAt (h : Here x j a) (r : Nat) (l : r < (codeword a).length) :
    result x ((j : Int)+2+(codeword a).length-r) = .input (codeword a)[r]! := by
  let w := putIndex a []
  let t := w.length-1-r
  have len : w.length = indexWidth x.atoms.val := by simp [w,putIndex_length]
  have lt : t < w.length := by rw [size] at l; unfold t; omega
  have eq : (codeword a)[r]! = w[t] := by
    rw [show (codeword a)[r]! = (codeword a)[r] by simp only [getElem!_pos (codeword a) r l]]
    exact List.getElem_reverse l
  rw [eq,size,show (j : Int)+2+indexWidth x.atoms.val-r = ((j+(t+3) : Nat) : Int) by
    rw [size] at l; unfold t; omega]
  apply plain x j a h (t+3) (by omega) (by omega)
  exact List.getElem?_eq_getElem lt

theorem endAt (h : Here x j a) :
    unpack (result x ((j : Int)+2+(codeword a).length+1)) = none := by
  let i := j+(3+indexWidth x.atoms.val)
  rw [size,show (j : Int)+2+indexWidth x.atoms.val+1 = i by unfold i; omega]
  rcases (span x j a h).2.1 with e | m
  · have eq : i = (encodeGame x).length := e
    have z : i ∉ startsAt x := by
      intro mem
      have := (RemainingMarks.initial x).below i (List.mem_reverse.mpr mem)
      omega
    have f : (BitTrack.read (result x i)).1 = false := by
      apply Bool.eq_false_iff.mpr; simp [ProgramMarks.marked_iff]; grind
    unfold result IndexPass.output BitTrack.tape at f ⊢
    rw [BitTrack.unpack] at f
    dsimp only at f
    rw [f,Machine.initialTape_blank _ _ (.inr (by
      rw [ProgramIndex.split] at eq; unfold payload at eq
      rw [List.length_append,show AuxHeader.aux.length = 2 from rfl]; omega))]
    rfl
  · obtain ⟨b,e⟩ := ReturnMark.marked x i m
    rw [e]; cases b <;> rfl

end ATL.Complexity.AtomSite
