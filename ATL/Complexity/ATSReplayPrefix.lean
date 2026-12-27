import ATL.Complexity.ATSReplayTrace
import ATL.Complexity.ATSOracleReply

/-! The finite run and the dialogue semantics agree on every prefix.
No restriction is placed on answers before or after a timeout. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a) (budget : Nat → Nat)

def Result.check (z : Word) : Result → Bool
  | .done b => b
  | .test q => (ATSSAT.check q (z.take q.length)).out

theorem Frame.follow_cons (b : Bool) (bs : Word) (x : Cursor n a) :
    follow T (b :: bs) ((controller T budget).poll x) =
      follow T bs ((controller T budget).poll (advance (controller T budget) x b)) := by
  rw [advance]
  cases e : (controller T budget).poll x with
  | halt => rw [e,follow,follow]
  | ask => rw [follow]; rfl

theorem Frame.follow_prefix {p : Nat} (w : Word) (v : Fin p → Bool) (i : Nat)
    (hi : i ≤ p) (bs : Word) :
    follow T ((List.ofFn v).take i ++ bs) ((controller T budget).poll
      ((controller T budget).start w)) =
        follow T bs ((controller T budget).poll (cursor T budget w v i)) := by
  induction i generalizing bs with
  | zero => rfl
  | succ i ih =>
    have le : i < p := hi
    rw [List.take_succ_eq_append_getElem (by simp [le]),List.append_assoc,
      List.singleton_append,List.getElem_ofFn,ih (by omega),follow_cons]
    simp only [cursor,replay,dif_pos le]

theorem Frame.prefix_eq {p : Nat} (w : Word) (v : Fin p → Bool) (i : Nat)
    (hi : i ≤ p) (z : Word) :
    (drive T (budget w.length) (initial T w) ((List.ofFn v).take i)).check z =
      checkReply z ((controller T budget).poll (cursor T budget w v i)) := by
  have e := follow_prefix T budget w v i hi []
  rw [List.append_nil] at e
  rw [drive_eq T _ _ _ _ (initial_models T w)]
  change (follow T _ ((controller T budget).poll ((controller T budget).start w))).check z = _
  rw [e]
  cases (controller T budget).poll (cursor T budget w v i) <;> rfl

end ATL.Complexity.ATSOracleTape
