import ATL.Complexity.ImplicitScanPhysical

/-! Scan a sequence of rows, rules or unary menu sizes.
Guard calls share the original token budget. Labels and destinations
have separate widths. Each counter is restored before reuse. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

inductive Phase
  | rows | labels | saveLabels | menus | value | saveMenus | count | rules
  | call (q : Q) | dest (last : Bool) | saveDest (last : Bool) | done

instance : Listing Phase where
  data := [.rows,.labels,.saveLabels,.menus,.value,.saveMenus,.count,.rules,
    .dest false,.dest true,.saveDest false,.saveDest true,.done] ++
    (Listing.data (A:=Q)).map Phase.call
  mem x := by
    cases x with
    | dest b | saveDest b => cases b <;> simp
    | _ => simp [Listing.mem]

inductive Track
  | body (i : K) | rows | labels | menus | rules | dest | tmp

instance : Listing Track where
  data := [.rows,.labels,.menus,.rules,.dest,.tmp] ++ (Listing.data (A:=K)).map Track.body
  mem x := by cases x <;> simp [Listing.mem]

def table (start : Phase) : Program Phase Track Bool where
  start := start
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .rows =>
      if (c .rows).isSome then (.labels,fun | .rows => .pop | _ => .stay)
      else (.done,fun _ => .stay)
    | .labels =>
      if (c .labels).isSome then
        (.labels,fun | .labels | .body .src => .pop | .tmp => .push true | _ => .stay)
      else (.saveLabels,fun _ => .stay)
    | .saveLabels =>
      if (c .tmp).isSome then
        (.saveLabels,fun | .labels => .push true | .tmp => .pop | _ => .stay)
      else (.menus,fun _ => .stay)
    | .menus =>
      if (c .menus).isSome then
        (.value,fun | .menus => .pop | .tmp => .push true | _ => .stay)
      else (.saveMenus,fun _ => .stay)
    | .value =>
      (if (c (.body .src)).getD false then .value else .menus,
        fun | .body .src => .pop | _ => .stay)
    | .saveMenus =>
      if (c .tmp).isSome then
        (.saveMenus,fun | .menus => .push true | .tmp => .pop | _ => .stay)
      else (match start with | .menus => .done | _ => .count,fun _ => .stay)
    | .count =>
      if (c (.body .src)).getD false then
        (.count,fun | .body .src => .pop | .rules => .push true | _ => .stay)
      else (.rules,fun | .body .src => .pop | _ => .stay)
    | .rules =>
      if (c .rules).isSome then
        (.call .start,fun | .rules => .pop | .body .slots => .push true | _ => .stay)
      else (match start with | .rules => .done | _ => .dest true,fun _ => .stay)
    | .call u =>
      if (Reader.scanner.answer u).isSome then (.dest false,fun _ => .stay)
      else
        let e := Reader.scanner.instruction u (fun i => c (.body i))
        (.call e.1,fun | .body i => e.2 i | _ => .stay)
    | .dest last =>
      if (c .dest).isSome then
        (.dest last,fun | .dest | .body .src => .pop | .tmp => .push true | _ => .stay)
      else (.saveDest last,fun _ => .stay)
    | .saveDest last =>
      if (c .tmp).isSome then
        (.saveDest last,fun | .dest => .push true | .tmp => .pop | _ => .stay)
      else (if last then .rows else .rules,fun _ => .stay)
    | .done => (.done,fun _ => .stay)

def liftState (r p k a z : Nat) (y : State Q K Bool) : State Phase Track Bool :=
  ⟨.call y.control,fun | .body i => y.stacks i | .rows => unary r | .labels => unary p | .menus => unary k | .rules => unary a | .dest => unary z | .tmp => []⟩

def atPos (q : Phase) (w : Word) (n r p k a b z t : Nat) : State Phase Track Bool :=
  ⟨q,fun | .body i => (pos .start w n 0 0 b 0).stacks i | .rows => unary r
         | .labels => unary p | .menus => unary k | .rules => unary a
         | .dest => unary z | .tmp => unary t⟩

end ATL.Complexity.Implicit.Stream
