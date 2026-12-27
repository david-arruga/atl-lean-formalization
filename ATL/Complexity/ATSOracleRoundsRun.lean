import ATL.Complexity.ATSOracleRoundsCommit

/-! Induction on the number of completed submissions. The last
submission uses the same packet format as every other submission,
including when a degree-zero power specifies a single round. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack
variable {p : Nat} {O : Word → Bool} {w : Word} {a : Fin p → Bool}

theorem prior (h : Replies O w a) (i : Nat) (lt : i < p) :
    Path O (beginAt w [] p) (i * cost w.length p)
      (beginAt w (past a i) (p-i)) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    exact Oracle.Path.refl _
  | succ i ih =>
    let r : Fin p := ⟨i,by omega⟩
    have e : afterBit w (past a r.val) (p-(r.val+1)) (a r) =
        beginAt w (past a (r.val+1)) (p-(r.val+1)) := by
      have ne : p-(r.val+1) ≠ 0 := by unfold r; simp only; omega
      rw [afterBit,if_neg ne,past_succ]; rfl
    have t := round h r
    rw [e] at t
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans t

theorem final_path (h : Replies O w a) (pos : 0 < p) :
    Path O (beginAt w [] p) (p * cost w.length p)
      ⟨.finish (a ⟨p-1,by omega⟩),memory w (List.ofFn a) 0,[]⟩ := by
  let r : Fin p := ⟨p-1,by omega⟩
  have eq : r.val+1 = p := by unfold r; simp only; omega
  have v : past a r.val ++ [a r] = List.ofFn a := by
    rw [← past_succ,eq,past]
    exact List.take_of_length_le (by simp)
  have last := (prior h r.val r.isLt).trans (round h r)
  rw [← Nat.succ_mul,afterBit,eq,Nat.sub_self,if_pos rfl,v] at last
  rw [show r.val.succ = p from eq] at last
  exact last

theorem decides_rounds {V : Language} {s k : Nat} (oracle : Exact O V s k) (w : Word) :
    let p := (w.length+2)^s
    ∃ b y, Path O (beginAt w [] p) (p * cost w.length p) ⟨.finish b,y,[]⟩ ∧
      (b = true ↔ ATSSequential.projection V s k w) := by
  obtain ⟨a,h⟩ := exists_replies O w ((w.length+2)^s)
  have pos : 0 < (w.length+2)^s := Nat.pow_pos (by omega)
  exact ⟨_,_,final_path h pos,(ATSSequential.final_iff pos (oracle.consistent h)).symm⟩

end ATL.Complexity.ATSOracleRounds
