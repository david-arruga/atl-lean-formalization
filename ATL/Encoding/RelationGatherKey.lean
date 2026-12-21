import ATL.Encoding.RelationGatherInner

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

variable (l m u a b y d o : Word) (ok member : Bool)

theorem header (n : Nat) :
    Local.run prog (n+1) (st .header (putHeader n l) m [] [] [] y [] d [] o) =
      st (.key true) l m [] [] [] y [] d [] o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem action (n : Nat) :
    Local.run prog (n+1) (st (.action member ok) (putHeader n l) m u [] b y [] d [] o) =
    st (.key (ok && (member || n == 0))) l m u [] (push (putHeader n []) b) y [] d [] o := by
  induction n generalizing b ok with
  | zero => simp only [beq_self_eq_true,Bool.or_true,Bool.and_true]; rfl
  | succ n ih =>
    have g := ih (true::b) (ok && member)
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at g ⊢
    cases member <;> cases ok <;> exact g

theorem inspect (x : Spine) (hx : x.length = m.length) :
    Local.run prog ((pack x).length + m.length + 1)
      (st (.key ok) (pack x ++ l) m u [] b y [] d [] o) =
      st (.mask (ok && key m x)) l [] (push m u) [] (push (pack x) b) y [] d [] o := by
  induction m generalizing u b ok x with
  | nil =>
    simp at hx
    subst x
    rw [key,Bool.and_true]
    rfl
  | cons c m ih =>
    cases x with
    | nil => contradiction
    | cons i x =>
      have g := action (pack x ++ l) m (c::u) b y d o ok c i
      have h := ih (c::u) (push (putHeader i []) b) (ok && (c || i == 0)) x (Nat.succ.inj hx)
      have e : putHeader i (pack x) = putHeader i [] ++ pack x := by rw [← putHeader_append]; rfl
      have r : push (c::m) u = push m (c::u) := by simp [push,List.append_assoc]
      rw [key,← Bool.and_assoc,r,pack,putHeader_length,List.length_cons,
        show i+1+(pack x).length+(m.length+1)+1 = i+1+((pack x).length+m.length+1)+1 by omega,
        Local.run,e,push_append,List.append_assoc,← putHeader_append,List.nil_append]
      exact join g h

theorem maskRun :
    Local.run prog (u.length+1) (st (.mask ok) l m u [] b y [] d [] o) =
      st (.candidate ok) l (push u m) [] [] b y [] d [] o := by
  induction u generalizing m with
  | nil => rfl
  | cons c u ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::m)

theorem candidate :
    Local.run prog b.length (st (.candidate ok) l m [] a b y [] d [] o) =
      st (.candidate ok) l m [] (push b a) [] y [] d [] o := by
  induction b generalizing a with
  | nil => rfl
  | cons c b ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::a)

theorem release :
    Local.run prog (a.length+1) (st .release l m [] a [] y [] d [] o) =
      st .outer l m [] [] [] y [] d [] o := by
  induction a with
  | nil => rfl
  | cons c a ih => exact ih

def keyTime (m : Word) (x : Spine) :=
  ((pack x).length+1 + ((pack x).length+m.length+1) + (m.length+1) + (pack x).length) + 1

theorem identify (x : Spine) (hx : x.length = m.length) :
    Local.run prog (keyTime m x) (st .outer (chunk x ++ l) m [] [] [] y [] d [] o) =
    st (.candidate (key m x)) l m [] (pack x) [] y [] d [] o := by
  have g := header (pack x ++ l) m y d o (pack x).length
  have h := inspect l m [] [] y d o true x hx
  have a := maskRun l [] m.reverse (pack x).reverse y d o (key m x)
  have f := candidate l m [] (pack x).reverse y d o (key m x)
  simp only [push,List.append_nil,List.reverse_reverse,List.length_reverse,Bool.true_and] at h a f
  have e : chunk x ≠ [] := by
    intro t
    have := congrArg List.length t
    simp [chunk,Layer.chunk,putHeader_length] at this
  have u : Local.step prog (st .outer (chunk x ++ l) m [] [] [] y [] d [] o) =
      st .header (chunk x ++ l) m [] [] [] y [] d [] o := by
    cases t : chunk x <;> first | contradiction | rfl
  rw [keyTime,Local.run,u,chunk,Layer.chunk,← putHeader_append]
  exact join (join (join g h) a) f

end ATL.Encoding.Listed.Relation.VM.Gather
