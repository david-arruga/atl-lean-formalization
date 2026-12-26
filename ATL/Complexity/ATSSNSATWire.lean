import ATL.Complexity.ATSSNSATWord

/-! Indexed header and query writer for the sequential reduction.
Each root is the third point of its level block. A computed offset
and the two masks avoid list indexing at every occurrence. -/
namespace ATL.Complexity.ATSSNSAT
open Encoding
variable {m n p : Nat}

theorem root_index (n : Nat) (r : Fin p) :
    (states n p).idxOf (.root r) = (8*n+3)*r.val+2 := by
  have aux (l : List (Fin p)) (e : r ∈ l) :
      (l.flatMap (block n)).idxOf (.root r) = (8*n+3)*l.idxOf r+2 := by
    induction l with
    | nil => contradiction
    | cons i l ih =>
      rw [List.flatMap_cons,List.idxOf_append]
      by_cases h : r = i
      · subst i
        rw [if_pos ((mem_block ..).mpr (show level (.root r : State n p) = r from rfl)),List.idxOf_cons_self,Nat.mul_zero]
        simp [block,ATSClauses.states,atLevel,List.idxOf_cons]
        rw [show (State.negative r == (State.root r : State n p)) = false by simp,
          show (State.middle r == (State.root r : State n p)) = false by simp]
        rfl
      · have d : (i == r) = false := by simp [Ne.symm h]
        rw [if_neg (fun e => h ((mem_block i (.root r : State n p)).mp e)),List.idxOf_cons,d,cond_false,ih ((List.mem_cons.mp e).resolve_left h),
          block_length,Nat.mul_succ]
        omega
  have at_r : (List.finRange p).idxOf r = r.val := by
    have l : r.val < (List.finRange p).length := by simp
    have a := (List.nodup_finRange p).idxOf_getElem _ l
    simpa using a
  exact (aux _ (List.mem_finRange r)).trans (by rw [at_r])

def rootPos (n : Nat) (r : Fin p) : Fin ((8*n+3)*p) :=
  ⟨(8*n+3)*r.val+2,by
    have := Nat.mul_le_mul_left (8*n+3) r.isLt
    rw [Nat.mul_succ] at this
    omega⟩

theorem root_bits (x : Instance m n p) (r : Fin p) :
    putIndex (rootPos n r) [] = (Listed.Field.dest (states n p).length).bits
      ((directory x).points.encode (.root r)) := by
  have index : ((directory x).points.encode (.root r)).val = (rootPos n r).val :=
    root_index n r
  suffices ∀ {a b : Nat} (ha : a = b) (i : Fin a) (j : Fin b), i.val = j.val →
      putIndex j [] = putIndex i [] from
    this (states_length n p) _ _ index
  rintro a _ rfl i j h
  rw [Fin.ext h]

theorem team_list (m p : Nat) :
    (team m p).toList = false :: List.replicate (m+p) true := by
  have e : (team m p).toList = (players m p).map Option.isSome := by
    apply List.ext_getElem
    · simp
    · intro i h hi
      simp [team]
  rw [e,players,List.map_cons,List.map_map]
  simp [Function.comp_def,List.map_const',both_length]

theorem full_list (m p : Nat) :
    (full m p).toList = List.replicate (m+p+1) true := by
  simp [full,players_length]

def tag (m p : Nat) : Vector Bool (players m p).length :=
  Vector.ofFn fun i => i.val != 0

theorem tag_eq (m p : Nat) : tag m p = team m p := by
  apply Vector.ext
  intro i h
  simp only [tag,team,Vector.getElem_ofFn,List.get_eq_getElem]
  cases i with
  | zero => rfl
  | succ i => simp [players]

def shortQuery (m p : Nat) : Nat → InputFormula (players m p).length 2
  | 0 => .disj (.atom 0) (.neg (.atom 0))
  | t+1 => .until (tag m p) (.neg (.atom 0))
      (.disj (.atom 1) (.next (full m p)
        (.neg (.disj (.neg (.atom 0)) (.neg (.next (full m p) (.neg (shortQuery m p t))))))))

theorem short_eq (m p t : Nat) : shortQuery m p t = query m p t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [shortQuery,query,tag_eq,ih]

/-- The suffix writer visits each constructor once. The charge
allows sixteen operations per output bit for constructor allocation,
mask generation, reading and appending, and fixed tags. -/
def question (m p t : Nat) : ATSClauses.Emit.Tape :=
  ⟨putTree (shortQuery m p t) [],16*(14+t*(42+3*(m+p+1))),by
    rw [putTree_length,short_eq,query_size,List.length_nil]
    omega⟩

theorem question_eq (m p t : Nat) :
    (question m p t).out = putTree (query m p t) [] := by
  simp only [question,short_eq]

end ATL.Complexity.ATSSNSAT
