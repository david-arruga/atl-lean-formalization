import ATL.Encoding.ArrivalHeadMachine

/-! Exact segment times for the local scanner. All forward passes leave
the remaining input untouched, and admit an arbitrary earlier prefix. -/
namespace ATL.Encoding.Listed.Forward.Head
open State
variable (l r : Word) (q : Query) (w : Nat) (o : Sink)

theorem read_length (n j : Nat) :
    run (n+1) (header l (putHeader n r) q w j o) =
      body ((putHeader n []).reverse ++ l) r q w (j+n) o := by
  induction n generalizing l j with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,run,step,ih,putHeader,List.reverse_cons,List.append_assoc,
      show j+1+n = j+(n+1) by omega]
    rfl

theorem read_body (p : Word) :
    run p.length (body l (p++r) q w p.length o) =
      body (p.reverse ++ l) r (p.foldl feed q) w 0 o := by
  induction p generalizing l q with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,List.cons_append,run,step,ih,List.reverse_cons,List.append_assoc]
    rfl

def copy (q : Query) (t : Word) (o : Sink) : Sink :=
  if answer q then ⟨t.reverse ++ o.bits,o.hits⟩ else o

theorem read_tag (t : Word) (s : Nat) :
    run t.length (tag l (t++r) q t.length s o) =
      tag (t.reverse ++ l) r q 0 (s+t.length) (copy q t o) := by
  induction t generalizing l s o with
  | nil => simp [copy,run]
  | cons b t ih =>
    rw [List.length_cons,List.cons_append,run,step,ih,List.reverse_cons,List.append_assoc,
      show s+1+t.length = s+(t.length+1) by omega]
    cases h : answer q <;> simp [copy,h]

theorem restore_width (s : Nat) :
    run s (reset l r q w s o) = reset l r q (w+s) 0 o := by
  induction s generalizing w with
  | zero => rfl
  | succ s ih => rw [run,step,ih,show w+1+s = w+(s+1) by omega]

theorem restore_query :
    run (debt q+1) (reset l r q w 0 o) = header l r (home q) w 0 o := by
  obtain ⟨a,i,u,v,b⟩ := q
  induction u generalizing a with
  | zero =>
    induction v generalizing i with
    | zero => rfl
    | succ v ih =>
      simp only [debt,Nat.zero_add,home,Nat.add_zero] at ih ⊢
      rw [run,step,show i+(v+1) = i+1+v by omega]
      exact ih _
  | succ u ih =>
    simp only [debt,Nat.succ_add,home] at ih ⊢
    rw [run,step,show a+(u+1) = a+1+u by omega]
    exact ih _

end ATL.Encoding.Listed.Forward.Head
