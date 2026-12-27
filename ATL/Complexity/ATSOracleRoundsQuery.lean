import ATL.Complexity.ATSOracleRoundsVisit
import ATL.Complexity.ATSOracleRoundsPacket

/-! The exact four traversals of the input and two traversals of
each history segment. All tracks are restored before the submission. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack ATSVerifier

def memory (w v : Word) (f : Nat) := bank w [] v.reverse [] (ones f) []

def beginAt (w v : Word) (f : Nat) : Frame :=
  ⟨.visit .header,memory w v f,[]⟩

theorem prefix_path (O : Word → Bool) (w v : Word) (f : Nat) :
    Path O (beginAt w v f) (4*w.length+4)
      ⟨.visit .seen,memory w v f,prefixOf w⟩ := by
  let lay := fun a b => bank a b v.reverse [] (ones f) []
  let inv := fun a b => lay b a
  have a := visit O .header lay (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) w [] []
  have b := visit O .undo inv (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) w.reverse [] (ones w.length ++ [false])
  have c := visit O .word lay (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) w [] (ones w.length ++ [false])
  have d := visit O .restore inv (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) w.reverse [] (prefixOf w)
  simp only [task,List.append_nil,List.nil_append,List.reverse_reverse,List.length_reverse,
    copies,skips,List.filterMap_some,Option.toList_none,Option.toList_some] at a b c d
  rw [prefixOf,header,← List.singleton_append,← List.append_assoc] at d ⊢
  exact (((a.trans b).trans c).trans d).mono (by omega)

theorem masks_path (O : Word → Bool) (w v : Word) (f : Nat) :
    Path O ⟨.visit .seen,memory w v f,prefixOf w⟩ (2*v.length+2*f+4)
      ⟨.ask,memory w v f,packet w v f⟩ := by
  let z := prefixOf w
  have a := visit O .seen (fun x y => bank w [] x y (ones f) []) (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) v.reverse [] z
  have b := visit O .absent (fun x y => bank w [] [] v x y) (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) (ones f) [] (z ++ ones v.length)
  have c := visit O .known (fun x y => bank w [] y x [] (ones f)) (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) v [] (z ++ ones v.length ++ zeros f)
  have d := visit O .pad (fun x y => bank w [] v.reverse [] y x) (fun _ _ => rfl)
    (by intro x a b; funext k; cases k <;> rfl) (ones f) [] (z ++ ones v.length ++ zeros f ++ v)
  simp only [task,List.append_nil,List.reverse_reverse,List.length_reverse,
    copies,List.filterMap_some,Option.toList_none,ones,List.reverse_replicate,
    List.length_replicate] at a b c d
  have run := (((a.trans b).trans c).trans d).mono
    (show v.length+1+(f+1)+(v.length+1)+(f+1) ≤ 2*v.length+2*f+4 by omega)
  simpa only [memory,packet,List.append_assoc,z,zeros,ones] using run

theorem query_path (O : Word → Bool) (w v : Word) (f : Nat) :
    Path O (beginAt w v f) (4*w.length+2*(v.length+f)+8)
      ⟨.ask,memory w v f,packet w v f⟩ :=
  ((prefix_path O w v f).trans (masks_path O w v f)).mono (by omega)

end ATL.Complexity.ATSOracleRounds
