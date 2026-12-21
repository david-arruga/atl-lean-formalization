import ATL.Encoding.ArrivalRowDispatch

/-! Enter with raw labels, one menu stack, a binary register, a unary
width and the output so far. The two menu copies have the same order. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack MenuControl

def boot (l s c w o : Word) : State :=
  ⟨.labels,⟨{ uniform [] with pending := s },l,c,[],w,o⟩⟩

def reversing (s r c w o : Word) : State :=
  ⟨.reverse,⟨{ uniform [] with pending := s, menu := r },[],c,[],w,o⟩⟩

def dup (r s c w o : Word) : State :=
  ⟨.duplicate,⟨{ uniform [] with pending := s, menu := r },[],c,s,w,o⟩⟩

theorem labels (l s c w o : Word) :
    run (l.length+1) (boot l s c w o) = reversing s [] c w (push l o) := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,run]
    change run (l.length+1) (boot l s c w (b::o)) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem reverse (s r c w o : Word) :
    run (s.length+1) (reversing s r c w o) = dup (push s r) [] c w o := by
  induction s generalizing r with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,run]
    change run (s.length+1) (reversing s (b::r) c w o) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem duplicate (r s c w o : Word) :
    run (r.length+1) (dup r s c w o) = gen c (push r s) w o (Layer.boot (push r s)) := by
  induction r generalizing s with
  | nil => rfl
  | cons b r ih =>
    rw [List.length_cons,run]
    change run (r.length+1) (dup r (b::s) c w o) = _
    rw [ih]
    simp [push,List.append_assoc]

def setup (l s : Word) := (l.length+1) + ((s.length+1) + (s.length+1))

theorem prepare (l s c w o : Word) :
    run (setup l s) (boot l s c w o) = gen c s w (push l o) (Layer.boot s) := by
  rw [setup,add,labels,add,reverse]
  have e := duplicate (push s []) [] c w (push l o)
  simp [push] at e ⊢
  exact e

end ATL.Encoding.Listed.Forward.RowMachine
