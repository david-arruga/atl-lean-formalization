import ATL.Encoding.RelationUnpack

namespace ATL.Encoding.Listed.Relation.VM.Unpack
open Forward
variable (x : Bare.Game)

theorem labels (l m d a f : Word) :
    Local.run prog (l.length+1) (stage x .labels l m d a f [] [] []) =
      stage x .menus [] m d a (l.reverse ++ f) [] [] [] := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::f)

theorem menus (m d a f g : Word) :
    Local.run prog (m.length+1) (stage x .menus [] m d a f g [] []) =
      stage x .dest [] [] d a f (m.reverse ++ g) [] [] := by
  induction m generalizing g with
  | nil => rfl
  | cons b m ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::g)

theorem dest (d a f g h : Word) :
    Local.run prog (d.length+1) (stage x .dest [] [] d a f g h []) =
      stage x .point [] [] [] a f g (d.reverse ++ h) [] := by
  induction d generalizing h with
  | nil => rfl
  | cons b d ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::h)

theorem move (a f g h j : Word) :
    Local.run prog a.length (stage x .point [] [] [] a f g h j) =
      stage x .point [] [] [] [] f g h (a.reverse ++ j) := by
  induction a generalizing j with
  | nil => rfl
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::j)

def ready (p : PC) := stage x p [] [] [] []
  (Streams.labels x) (Streams.menus x) (Streams.destinations x) (point x)

def duration := ((Streams.labels x).reverse.length+1) +
  (((Streams.menus x).reverse.length+1) +
    (((Streams.destinations x).reverse.length+1)+(point x).reverse.length))

theorem prepare :
    Local.run prog (duration x) (entry x) = ready x .point := by
  rw [duration,entry,Local.add,labels,Local.add,menus,Local.add,dest,move]
  simp only [ready,List.reverse_reverse,List.append_nil]

def time := startTime x + duration x + 1

theorem first :
    Local.run prog (time x) (launch (Bare.bits x).reverse []) = ready x .done ∧
    ∀ n, prog.final (Local.run prog n (launch (Bare.bits x).reverse [])).pc = true ↔ time x ≤ n := by
  have g : Local.run prog (startTime x + duration x) (launch (Bare.bits x).reverse []) =
      ready x .point := by rw [Local.add,enter,prepare]
  exact Local.halt prog g rfl rfl rfl

def init (t : Physical.Tape) : Local.System PC :=
  ⟨.fetch .input,{Stack.uniform (Physical.place []) with menu := t}⟩

theorem physical :
    let a := init (Physical.place (Bare.bits x).reverse)
    Local.after prog (2*time x) a = Local.install (ready x .done) ∧
    ∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ 2*time x ≤ n :=
  Local.physical prog (first x)

end ATL.Encoding.Listed.Relation.VM.Unpack
