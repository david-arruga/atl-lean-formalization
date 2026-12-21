import ATL.Encoding.RelationCut

/-! A charged two-pass copy. Its second pass alone also splits a
reversed mask into two forward masks, one per game. -/
namespace ATL.Encoding.Listed.Relation.VM.Copies
open Forward Stack MenuControl

inductive PC where
  | reverse | send | done
  deriving Repr, DecidableEq

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .reverse,h => match h.right with
    | none => (.send,idle)
    | some b => (.reverse,{idle with right := .pop,pending := .push b})
  | .send,h => match h.pending with
    | none => (.done,idle)
    | some b => (.send,{idle with pending := .pop,left := .push b,right := .push b})
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def st (p : PC) (r v l : Word) : Local.State PC :=
  ⟨p,{uniform [] with right := r, pending := v, left := l}⟩

theorem reverse (w v : Word) :
    Local.run prog (w.length+1) (st .reverse w v []) = st .send [] (push w v) [] := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::v)

theorem send (v w : Word) :
    Local.run prog v.length (st .send w v w) = st .send (push v w) [] (push v w) := by
  induction v generalizing w with
  | nil => rfl
  | cons c v ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::w)

def ready (w : Word) := Local.install (st .done w [] w)

theorem halves (w : Word) :
    (Driver.localTape prog).First (Local.install (st .send [] w.reverse []))
      (2*(w.length+1)) (ready w) := by
  have g := send w.reverse []
  simp only [push,List.append_nil,List.length_reverse,List.reverse_reverse] at g
  exact Driver.localFirst _ (Local.physical prog (Local.halt prog g rfl rfl rfl))

def time (w : Word) := w.length+1+w.length+1

theorem first (w : Word) :
    (Driver.localTape prog).First (Local.install (st .reverse w [] []))
      (2*time w) (ready w) := by
  have g := reverse w []
  have h := send w.reverse []
  simp only [push,List.append_nil,List.length_reverse,List.reverse_reverse] at g h
  have a : Local.run prog (w.length+1+w.length) (st .reverse w [] []) = st .send w [] w := by
    rw [Local.add,g,h]
  exact Driver.localFirst _ (Local.physical prog (Local.halt prog a rfl rfl rfl))

end ATL.Encoding.Listed.Relation.VM.Copies
