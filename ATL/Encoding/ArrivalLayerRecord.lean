import ATL.Encoding.ArrivalLayerFields

/-! A record of length L and an action a produce one longer record in
exactly 2L + 2a + 5 ticks, two more than the emitted bit length. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack MenuControl

theorem chunk_length (p : Word) : (chunk p).length = 2*p.length+1 := by
  rw [chunk,putHeader_length]
  omega

theorem split (a : Nat) (p : Word) :
    chunk (putHeader a p) =
      unary (a+1) ++ (putHeader p.length [] ++ (putHeader a [] ++ p)) := by
  rw [chunk,putHeader_length,header,unary_append]
  simp only [header,List.append_assoc,List.cons_append,List.nil_append]

theorem record (s l r o p : Word) (a : Nat) :
    Local.run prog ((chunk (putHeader a p)).length+2)
      (st .record s l (chunk p ++ r) o a 0 0) =
      st .record s (push (chunk p) l) r (push (chunk (putHeader a p)) o) a 0 0 := by
  have n : (chunk (putHeader a p)).length+2 =
      (a+1 + (p.length+1 + (a+1 + (p.length+1)))) + 1 := by
    rw [chunk_length,putHeader_length]
    omega
  have e : Local.step prog (st .record s l (chunk p ++ r) o a 0 0) =
      st .grow s l (chunk p ++ r) o a 0 0 := by
    rw [chunk,← putHeader_append]
    cases p.length <;> rfl
  rw [n,Local.run,e,Local.add,grow,Nat.zero_add,show chunk p = putHeader p.length p from rfl,← putHeader_append,Local.add,
    measure,Nat.zero_add,Local.add,code,Nat.zero_add,payload,split]
  have c : putHeader p.length p = putHeader p.length [] ++ p := by
    rw [← putHeader_append,List.nil_append]
  rw [c]
  simp only [push_append]

def expanded (a : Nat) (ps : List Word) := stream (ps.map (putHeader a))

theorem records (s l o : Word) (ps : List Word) (a : Nat) :
    Local.run prog ((expanded a ps).length+2*ps.length) (st .record s l (stream ps) o a 0 0) =
      st .record s (push (stream ps) l) [] (push (expanded a ps) o) a 0 0 := by
  induction ps generalizing l o with
  | nil => rfl
  | cons p ps ih =>
    have e : expanded a (p::ps) = chunk (putHeader a p) ++ expanded a ps := rfl
    have d : stream (p::ps) = chunk p ++ stream ps := rfl
    rw [e,d,List.length_append,List.length_cons,show ∀ m n k : Nat,
      m+n+2*(k+1) = m+2+(n+2*k) by intros; omega,Local.add,record,ih,push_append,push_append]

end ATL.Encoding.Listed.Forward.Layer
