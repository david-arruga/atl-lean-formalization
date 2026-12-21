import ATL.Encoding.RelationGatherCompare

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

def tests : Spine → Spine → Nat
  | i::x,j::y => (max i j + 1 + tests x y) + 1
  | _,_ => 1

variable (l m u a b y v d e o : Word) (ok : Bool)

theorem pick (x z : Spine) (hx : x.length = m.length) (hz : z.length = m.length) :
    Local.run prog (tests x z)
      (st (.pick ok) l m u (pack x ++ a) b (pack z ++ y) v d e o) =
    st (.restore (ok && hit m x z)) l [] (push m u) a (push (pack x) b)
      y (push (pack z) v) d e o := by
  induction m generalizing u b v ok x z with
  | nil =>
    simp at hx hz
    subst x z
    rw [hit,Bool.and_true]
    rfl
  | cons c m ih =>
    cases x with
    | nil => contradiction
    | cons i x =>
      cases z with
      | nil => contradiction
      | cons j z =>
        have g := compare l m (c::u) (pack x ++ a) b (pack z ++ y) v d e o ok c i j
        have h := ih (c::u) (push (putHeader i []) b) (push (putHeader j []) v)
          (ok && (!c || j == i)) x z (Nat.succ.inj hx) (Nat.succ.inj hz)
        rw [tests,Local.run,hit,← Bool.and_assoc]
        have eq (n : Nat) (w : Word) : putHeader n w = putHeader n [] ++ w := by
          rw [← putHeader_append]; rfl
        simp only [pack,eq i (pack x),eq j (pack z),push_append,List.append_assoc]
        have r : push (c::m) u = push m (c::u) := by simp [push,List.append_assoc]
        rw [r,← putHeader_append,← putHeader_append,List.nil_append,List.nil_append]
        exact join g h

theorem cost (x z : Spine) (h : x.length = z.length) :
    tests x z ≤ (pack x).length + (pack z).length + 1 := by
  induction x generalizing z with
  | nil => cases z <;> first | contradiction | exact Nat.le_refl _
  | cons i x ih =>
    cases z with
    | nil => contradiction
    | cons j z =>
      have := ih z (Nat.succ.inj h)
      rw [tests,pack,pack,putHeader_length,putHeader_length]
      omega

theorem skip (n : Nat) :
    Local.run prog (n+1) (st .skip l m u a b (putHeader n y) v d e o) =
      st (.pick true) l m u a b y (push (putHeader n []) v) d e o := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (true::v)

theorem restoreMask :
    Local.run prog (u.length+1) (st (.restore ok) l m u a b y v d e o) =
      st (.reset ok) l (push u m) [] a b y v d e o := by
  induction u generalizing m with
  | nil => rfl
  | cons c u ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::m)

def mark (ok : Bool) (o : Word) := if ok then true::o else o

theorem restoreRef :
    Local.run prog (b.length+1) (st (.reset ok) l m u a b y v d e o) =
      st (.emit ok) l m u (push b a) [] y v d e (mark ok o) := by
  induction b generalizing a with
  | nil => cases ok <;> rfl
  | cons c b ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::a)

theorem emit (n : Nat) :
    Local.run prog (n+1) (st (.emit ok) l m u a b y v (putHeader n d) e o) =
      st .inner l m u a b y v d (push (putHeader n []) e)
        (if ok then push (putHeader n []) o else o) := by
  induction n generalizing e o with
  | zero => cases ok <;> rfl
  | succ n ih =>
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    cases ok
    · exact ih (true::e) o
    · exact ih (true::e) (true::o)

end ATL.Encoding.Listed.Relation.VM.Gather
