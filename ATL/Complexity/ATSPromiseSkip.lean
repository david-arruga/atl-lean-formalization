import ATL.Complexity.ATSPromiseProposal

/-! A single scanner for nested listed prefixes. Each active address
consumes one fixed width from the source. Save and restore that width
and do the same for the label count and number of menus per row.
The scanner can also start inside a row or inside a menu. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSPrintIndex

inductive Q
  | rows | labels | reset | menus | rewind | count | actions | size | dest | bits | back | done
instance : Listing Q where
  data := [.rows,.labels,.reset,.menus,.rewind,.count,.actions,.size,.dest,.bits,.back,.done]
  mem i := by cases i <;> simp

inductive K
  | src | rows | labels | menus | actions | dest | width | tmp | saved
instance : Listing K where
  data := [.src,.rows,.labels,.menus,.actions,.dest,.width,.tmp,.saved]
  mem i := by cases i <;> simp

def idle (q : Q) : Q × Edits K Bool := (q,fun _ => .stay)

def scanner (start : Q) : Program Q K Bool where
  start := start
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .rows =>
      if (c .rows).isSome then (.labels,fun | .rows => .pop | _ => .stay)
      else idle .done
    | .labels =>
      if (c .labels).isSome then
        (.labels,fun | .labels | .src => .pop | .tmp => .push true | _ => .stay)
      else idle .reset
    | .reset =>
      if (c .tmp).isSome then (.reset,fun | .labels => .push true | .tmp => .pop | _ => .stay)
      else idle .menus
    | .menus =>
      if (c .menus).isSome then (.count,fun | .menus => .pop | .saved => .push true | _ => .stay)
      else idle .rewind
    | .rewind =>
      if (c .saved).isSome then (.rewind,fun | .menus => .push true | .saved => .pop | _ => .stay)
      else idle .rows
    | .count =>
      if c .src == some true then (.count,fun | .src => .pop | .actions => .push true | _ => .stay)
      else (.actions,fun | .src => .pop | _ => .stay)
    | .actions =>
      if (c .actions).isSome then (.size,fun | .actions => .pop | _ => .stay)
      else idle .menus
    | .size =>
      if c .src == some true then (.size,fun | .src => .pop | .dest => .push true | _ => .stay)
      else (.dest,fun | .src => .pop | _ => .stay)
    | .dest =>
      if (c .dest).isSome then (.bits,fun | .dest => .pop | _ => .stay)
      else idle .actions
    | .bits =>
      if (c .width).isSome then
        (.bits,fun | .width | .src => .pop | .tmp => .push true | _ => .stay)
      else idle .back
    | .back =>
      if (c .tmp).isSome then (.back,fun | .width => .push true | .tmp => .pop | _ => .stay)
      else idle .dest
    | .done => idle .done

def pos (phase : Q) (w : Word) (r p k a d z t b : Nat) : State Q K Bool :=
  ⟨phase,fun
    | .src => w
    | .rows => unary r
    | .labels => unary p
    | .menus => unary k
    | .actions => unary a
    | .dest => unary d
    | .width => unary z
    | .tmp => unary t
    | .saved => unary b⟩

end ATL.Complexity.ATSPromise.Skip
