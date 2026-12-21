import ATL.Encoding.RelationNestY

/-! Advance one list of destinations without interpreting its values.
Moving complete lists to a log also permits advancing a row later. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append values block)

def skipLoop := Cmd.loop (fun h => h.left == some true) (take .left ⋄ field .left)
def advance := skipLoop ⋄ take .left
def advanceTime (xs : List Nat) := 2*(values xs).length+1+1

variable (f : Keep) (l r : Word) (w : Nat) (o : Word)

theorem skipScan (xs : List Nat) (a : Word) :
    Runs skipLoop (Framed.ready {f with xs := a} (values xs ++ false::l) r w o)
      (Framed.ready {f with xs := push (values xs) a} (false::l) r w o) (2*(values xs).length+1) := by
  induction xs generalizing a with
  | nil => exact .stop rfl
  | cons i xs ih =>
    let t := values xs ++ false::l
    have e := skip .left f (true::a) t r w o i
    have z := ih (push (putHeader i []) (true::a))
    have p : values (i::xs) = Gather.answer i ++ values xs := rfl
    have b : push (Gather.answer i) a = push (putHeader i []) (true::a) := by
      simp [Gather.answer,push,List.append_assoc]
    rw [p,List.length_append,push_append,b,List.append_assoc,Gather.answer,List.cons_append,
      ← putHeader_append,List.nil_append,List.length_cons,putHeader_length,List.length_nil,
      show 2*(i+1+0+1+(values xs).length)+1 = 1+(1+(2*i+1+1))+(2*(values xs).length+1) by omega]
    exact .more rfl (.seq (.act _ _) e) z

theorem advanceRun (xs : List Nat) (a : Word) :
    Runs advance (Framed.ready {f with xs := a} (values xs ++ false::l) r w o)
      (Framed.ready {f with xs := false::push (values xs) a} l r w o) (advanceTime xs) :=
  .seq (skipScan f l r w o xs a) (.act _ _)

end ATL.Encoding.Listed.Relation.VM.Nest
