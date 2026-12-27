import ATL.Complexity.ATSCheckedToken

/-! Inspect a prefix of at most n tokens, stopping early when the
last pending tree has been read. The separate token predicate checks
the tag, address and payload at every live boundary. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack
open ATSPrintIndex (unary)

inductive Q
  | start | first (a : Bool) | second (a b : Bool)
  | eat (mask : Bool) | restore (mask : Bool) | done

instance : Listing Q where
  data := [.start,.first false,.first true,.second false false,.second false true,
    .second true false,.second true true,.eat false,.eat true,.restore false,.restore true,.done]
  mem i := by
    cases i with
    | second a b => cases a <;> cases b <;> simp
    | first a | eat a | restore a => cases a <;> simp
    | _ => simp

inductive K | src | count | slots | mask | width | tmp
instance : Listing K where
  data := [.src,.count,.slots,.mask,.width,.tmp]
  mem i := by cases i <;> simp

def payload (m : Bool) : K := if m then .mask else .width

def third (a b c : Bool) : Q × Op Bool := match a,b,c with
  | false,false,false => (.eat false,.pop)
  | false,false,true => (.start,.stay)
  | false,true,false => (.start,.push true)
  | true,false,true => (.eat true,.push true)
  | _,_,_ => (.eat true,.stay)

def scanner : Program Q K Bool where
  start := .start
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .start =>
      if (c .count).isSome && (c .slots).isSome then
        (.first ((c .src).getD false),fun | .src | .count => .pop | _ => .stay)
      else (.done,fun _ => .stay)
    | .first a => (.second a ((c .src).getD false),fun | .src => .pop | _ => .stay)
    | .second a b =>
      let u := third a b ((c .src).getD false)
      (u.1,fun | .src => .pop | .slots => u.2 | _ => .stay)
    | .eat m =>
      if (c (payload m)).isSome then
        (.eat m,fun | .src => .pop | .tmp => .push true
                    | .mask => if m then .pop else .stay
                    | .width => if m then .stay else .pop
                    | _ => .stay)
      else (.restore m,fun _ => .stay)
    | .restore m =>
      if (c .tmp).isSome then
        (.restore m,fun | .tmp => .pop
                        | .mask => if m then .push true else .stay
                        | .width => if m then .stay else .push true
                        | _ => .stay)
      else (.start,fun _ => .stay)
    | .done => (.done,fun _ => .stay)

def pos (q : Q) (w : Word) (n s k z t : Nat) : State Q K Bool :=
  ⟨q,fun | .src => w | .count => unary n | .slots => unary s
         | .mask => unary k | .width => unary z | .tmp => unary t⟩

end ATL.Complexity.ATSPromise.Syntax
