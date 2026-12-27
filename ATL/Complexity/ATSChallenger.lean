import ATL.Complexity.ATSFlagScanLength
namespace ATL.Complexity.ATSFlagScan
open ATSClauses

theorem challenger {m n : Nat} (x : Instance m n) (j : Fin n) :
    One.choices x none none j =
      false :: (List.finRange n).flatMap (fun i => List.replicate 8 (i == j)) := by
  have constant (i : Fin n) (ps : List Pattern) :
      ps.map (fun _ => i == j) = List.replicate ps.length (i == j) := by
    induction ps with
    | nil => rfl
    | cons h t ih => rw [List.map_cons,ih,List.length_cons,List.replicate_succ]
  simp only [One.choices,One.test,states,List.map_cons,List.map_flatMap,
    List.map_map,Function.comp_def,bit,constant,eight]

theorem challenger_size {m n : Nat} (x : Instance m n) (j : Fin n) :
    (flags (One.choices x none none j)).length = 16*n+3 := by
  simp only [ATSFlagScan.flags_length,One.choices,List.length_map,states_length]
  omega

open Encoding
namespace Burst

def chunk (xs : Word) := xs.flatMap fun b => [true,b]
def block (b : Bool) := chunk (List.replicate 8 b)
def blanks (n : Nat) := (List.replicate n (block false)).flatten

theorem blanks_succ (n : Nat) : blanks (n+1) = block false ++ blanks n := by
  rw [blanks,List.replicate_succ,List.flatten_cons]; rfl

theorem blanks_end (n : Nat) : blanks (n+1) = blanks n ++ block false := by
  induction n with
  | zero => simp [blanks]
  | succ n ih => rw [blanks_succ (n+1),ih,← List.append_assoc,← blanks_succ,ih]

theorem split (n : Nat) (j : Fin n) (mid : Word) :
    (List.finRange n).flatMap (fun i => if i == j then mid else block false) =
      blanks j.val ++ (mid ++ blanks (n-1-j.val)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Fin.succ_ne_zero,List.map_const',blanks, List.flatMap_def]
    · simp only [Ne.symm (Fin.succ_ne_zero k),beq_iff_eq,↓reduceIte,
        Fin.succ_inj,Fin.val_succ]
      simp only [beq_iff_eq] at ih
      rw [ih k,blanks_succ,List.append_assoc,show n+1-1-(k.val+1) = n-1-k.val by omega]

def packet (n j : Nat) (mid : Word) :=
  [true,false] ++ (blanks j ++ (mid ++ (blanks (n-1-j) ++ [false])))

theorem exact_challenge {m n : Nat} (x : Instance m n) (j : Fin n) :
    flags (One.choices x none none j) = packet n j.val (block true) := by
  rw [challenger,flags,pack,List.flatMap_cons,List.flatMap_assoc,packet,← List.append_assoc
    (block true),← List.append_assoc (blanks _),← split]
  simp only [List.cons_append,List.nil_append]
  congr 4
  funext i
  cases i == j <;> rfl

end Burst
end ATL.Complexity.ATSFlagScan
