import ATL.Encoding.ListedProjectFields

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

variable {q : Nat}

def lane (s : Store) (d n : Nat) : Store :=
  {s with items := marks n,width := marks d,used := []}

theorem oneId (s : Store) (d n : Nat) (x : Word) (h : x.length = d) (f c : Bool) :
    Steps (.item f c,lane {s with src := x ++ s.src} d (n+1)) (2*d+3)
      (.item f c,lane (save s c x) d n) := by
  subst d
  rw [show 2*x.length+3 = (x.length+1+(x.length+1))+1 by omega]
  refine .more rfl ?_
  have a := bits (lane s x.length n) x 0 f c
  rw [Nat.zero_add] at a
  have b := reset (save (lane s x.length n) c x) 0 x.length f c
  rw [Nat.zero_add] at b
  exact a.join b

theorem payload (s : Store) (xs : List (Fin q)) (f c : Bool) :
    let x := xs.flatMap (Field.dest q).bits
    Steps (.item f c,lane {s with src := x ++ s.src} (indexWidth q) xs.length)
      (xs.length*(2*indexWidth q+3)+1)
      (.slot f,lane (save s c x) (indexWidth q) 0) := by
  dsimp only
  induction xs generalizing s with
  | nil => simp only [List.flatMap_nil,List.length_nil,save_nil,Nat.zero_mul]; exact .more rfl (.refl _)
  | cons a xs ih =>
    rw [List.flatMap_cons, List.append_assoc,← save_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (xs.length*_ ),Nat.add_assoc]
    have h : ((Field.dest q).bits a).length = indexWidth q := by
      simp [Field.dest,Block.index,putIndex_length]
    exact (oneId {s with src := xs.flatMap (Field.dest q).bits ++ s.src} _ xs.length _ h f c).join
      (ih (save s c ((Field.dest q).bits a)))

def field (xs : List (Fin q)) := (Field.dest q).list.bits xs

def fieldTime (xs : List (Fin q)) :=
  xs.length+1+(xs.length*(2*indexWidth q+3)+1)

theorem proposal (s : Store) (xs : List (Fin q)) (f c : Bool) :
    Steps (.size f c,lane {s with src := field xs ++ s.src} (indexWidth q) 0)
      (fieldTime xs) (.slot f,lane (save s c (field xs)) (indexWidth q) 0) := by
  have e : field xs = putHeader xs.length [] ++ xs.flatMap (Field.dest q).bits := rfl
  rw [e,List.append_assoc,← save_append,← putHeader_append,List.nil_append]
  have h := size (lane {s with src := xs.flatMap (Field.dest q).bits ++ s.src}
    (indexWidth q) 0) xs.length 0 f c
  rw [Nat.zero_add] at h
  exact h.join (payload (save s c (putHeader xs.length [])) xs f c)

end ATL.Encoding.Listed.Wire.Pull.Project
