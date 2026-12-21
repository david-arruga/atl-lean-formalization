import ATL.Encoding.ArrivalEngineDirectory

/-! Reverse two segments onto the untouched query. The delimiters are
stack bottoms, so no additional input or output symbol is needed. -/
namespace ATL.Encoding.Listed.Forward.Engine
def buffer (d : Deck Word) (q : PC) (i f o : Word) : State :=
  ⟨q,⟨{ d.aux with input := i, refs := f },{ d.data with result := o }⟩⟩

theorem dictionary (d : Deck Word) (i f o : Word) :
    run o.length (buffer d .rows i f o) = buffer d .rows (o.reverse ++ i) f [] := by
  induction o generalizing i with
  | nil => rfl
  | cons b o ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::i)

theorem references (d : Deck Word) (i f : Word) :
    run f.length (buffer d .refs i f []) = buffer d .refs (f.reverse ++ i) [] [] := by
  induction f generalizing i with
  | nil => rfl
  | cons b f ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::i)

def moves (d : Deck Word) := d.data.result.length + (1+d.aux.refs.length)

def word (d : Deck Word) := d.aux.refs.reverse ++ (d.data.result.reverse ++ d.aux.input)

theorem transfer (d : Deck Word) :
    run (moves d) ⟨.rows,d⟩ = buffer d .refs (word d) [] [] := by
  change run _ (buffer d .rows d.aux.input d.aux.refs d.data.result) = _
  rw [moves,add,dictionary,add 1]
  exact references _ _ _

theorem output (x : GameInput) :
    word (finalDeck x) = (Tape.assemble (Slices.view x)).1.1 := by
  rw [← Preamble.join]
  simp only [word,finalDeck,directory,enter,List.reverse_append,MenuControl.push,
    List.append_nil,List.reverse_reverse,Preamble.assembled,List.append_assoc]

theorem length (d : Deck Word) : moves d ≤ (word d).length+1 := by
  simp only [moves,word,List.length_append,List.length_reverse]
  omega

end ATL.Encoding.Listed.Forward.Engine
