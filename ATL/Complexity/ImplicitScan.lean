import ATL.Complexity.ImplicitAtomic
import ATL.Complexity.ATSCheckedTree

/-! A bounded look at a guard. Reuse the formula scanner's finite
control and tracks. In this program .eat true reads a unary action.
The mask track stays empty. Missing bits default to false solely for
movement. The independent boundary tests below check the actual bits. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise.Syntax (K Q pos)
open ATSPrintIndex (unary)

def third (a b c : Bool) : Q × Op Bool := match a,b,c with
  | false,false,false => (.start,.pop)
  | false,false,true => (.eat false,.pop)
  | false,true,false => (.start,.stay)
  | false,true,true | true,false,false => (.start,.push true)
  | _,_,_ => (.done,.stay)

def scanner : Program Q K Bool where
  start := .start
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c := match q with
    | .done => (.done,fun _ => .stay)
    | .start =>
      if (c .count).isSome && (c .slots).isSome then
        (.first ((c .src).getD false),fun | .src | .count => .pop | _ => .stay)
      else (.done,fun _ => .stay)
    | .first a => (.second a ((c .src).getD false),fun | .src => .pop | _ => .stay)
    | .second a b =>
      let u := third a b ((c .src).getD false)
      (u.1,fun | .src => .pop | .slots => u.2 | _ => .stay)
    | .eat false =>
      if (c .width).isSome then
        (.eat false,fun | .src | .width => .pop | .tmp => .push true | _ => .stay)
      else (.restore false,fun _ => .stay)
    | .restore _ =>
      if (c .tmp).isSome then
        (.restore false,fun | .tmp => .pop | .width => .push true | _ => .stay)
      else (.eat true,fun _ => .stay)
    | .eat true =>
      (if (c .src).getD false then .eat true else .start,
        fun | .src => .pop | _ => .stay)

end ATL.Complexity.Implicit.Reader
