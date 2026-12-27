import ATL.Complexity.ATSOracleRoundsQuery

/-! Query, record the returned bit and test the remaining counter.
These three ticks include the dispatch that clears the query. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack

def afterBit (w v : Word) (f : Nat) (b : Bool) : Frame :=
  ⟨if f = 0 then .finish b else .visit .header,memory w (v ++ [b]) f,[]⟩

theorem submit (O : Word → Bool) (w v : Word) (f : Nat) (z : Word) :
    Oracle.tick controller O ⟨.ask,memory w v f,z⟩ =
      ⟨.commit (O z),memory w v f,[]⟩ := by
  rw [Oracle.ask_unchanged controller O _ (l := .commit false) (r := .commit true) rfl rfl]
  cases O z <;> rfl

theorem commit (O : Word → Bool) (w v : Word) (f : Nat) (b : Bool) :
    Oracle.tick controller O ⟨.commit b,memory w v (f+1),[]⟩ =
      ⟨.test b,memory w (v ++ [b]) f,[]⟩ := by
  simp only [Oracle.tick,controller,nextAnswer,Oracle.deliver,Oracle.issue,action,
    Oracle.respond,memory,List.reverse_append,List.reverse_singleton]
  congr 1
  funext k
  cases k <;> rfl

theorem test (O : Word → Bool) (w v : Word) (f : Nat) (b : Bool) :
    Oracle.tick controller O ⟨.test b,memory w (v ++ [b]) f,[]⟩ =
      afterBit w v f b := by
  cases f <;> rfl

theorem reply_path (O : Word → Bool) (w v : Word) (f : Nat) (z : Word) :
    Path O ⟨.ask,memory w v (f+1),z⟩ 3 (afterBit w v f (O z)) :=
  ((Oracle.Path.step (submit O w v (f+1) z)).trans
    (Oracle.Path.step (commit O w v f (O z)))).trans
      (Oracle.Path.step (test O w v f (O z)))

def cost (n p : Nat) := 4*n+2*p+11

theorem round_path (O : Word → Bool) (w v : Word) (f : Nat) :
    Path O (beginAt w v (f+1)) (cost w.length (v.length+(f+1)))
      (afterBit w v f (O (packet w v (f+1)))) :=
  (query_path O w v (f+1)).trans (reply_path O w v f _)

variable {p : Nat} {O : Word → Bool} {w : Word} {a : Fin p → Bool}

theorem round (h : Replies O w a) (r : Fin p) :
    Path O (beginAt w (past a r.val) (p-r.val)) (cost w.length p)
      (afterBit w (past a r.val) (p-(r.val+1)) (a r)) := by
  have x := round_path O w (past a r.val) (p-(r.val+1))
  rw [show p-(r.val+1)+1 = p-r.val by omega,
    past_length a (Nat.le_of_lt r.isLt),Nat.add_sub_of_le (Nat.le_of_lt r.isLt),
    packet_eq,h r] at x
  exact x

end ATL.Complexity.ATSOracleRounds
