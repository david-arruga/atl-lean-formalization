import ATL.Complexity.WordISA

/-! A closed program for X from the two input banks. The conjunction
pass visits all vertices. Only the disjunction pass writes to the
result region. Each call site has its own static return label. -/
namespace ATL.Complexity.NextCode
open WordISA

inductive PC where
  | entry | lookup | scale | output | size
  | reset | dec | zeroHead | zeroDegree | first
  | test | second | advance | key | value | oldHead | saveLink
  | saveItem | setHead | degree | increase | setDegree | indexed
  | beginPass (all : Bool)
  | row (all : Bool)
  | init (all : Bool)
  | head (all : Bool)
  | check (all : Bool)
  | item (all : Bool)
  | cutoff | address | child | pending | temp
  | combine (all : Bool)
  | link (all : Bool)
  | ret (all : Bool)
  | result
  | inc (all : Bool)
  | endPass (all : Bool)
  | install | finish | done

def code : PC → Ins PC
  | .entry => .calc .j .sub .top .one .lookup
  | .lookup => .load .src .ids (.reg .j) .scale
  | .scale => .calc .src .mul (.reg .src) .q .output
  | .output => .calc .dst .mul .row .q .size
  | .size => .calc .i .add .n .zero .reset
  | .reset => .lt .zero (.reg .i) .dec .first
  | .dec => .calc .i .sub (.reg .i) .one .zeroHead
  | .zeroHead => .save .head (.reg .i) .zero .zeroDegree
  | .zeroDegree => .save .degree (.reg .i) .zero .reset
  | .first => .calc .j .add .zero .zero .test
  | .test => .lt (.reg .j) .e .advance .second
  | .second => .lt .e (.reg .j) .advance .indexed
  | .advance => .calc .j .add (.reg .j) .one .key
  | .key => .load .u .key (.reg .j) .value
  | .value => .load .v .value (.reg .j) .oldHead
  | .oldHead => .load .h .head (.reg .u) .saveLink
  | .saveLink => .save .link (.reg .j) (.reg .h) .saveItem
  | .saveItem => .save .item (.reg .j) (.reg .v) .setHead
  | .setHead => .save .head (.reg .u) (.reg .j) .degree
  | .degree => .load .h .degree (.reg .u) .increase
  | .increase => .calc .h .add (.reg .h) .one .setDegree
  | .setDegree => .save .degree (.reg .u) (.reg .h) .test
  | .indexed => .jump (.beginPass true)
  | .beginPass a => .calc .i .add .zero .zero (.row a)
  | .row a => .lt (.reg .i) (if a then .n else .q) (.init a) (.endPass a)
  | .init a => .calc .v .add (if a then .one else .zero) .zero (.head a)
  | .head a => .load .j .head (.reg .i) (.check a)
  | .check a => .lt .zero (.reg .j) (.item a) (.ret a)
  | .item a => .load .u .item (.reg .j) (if a then .cutoff else .temp)
  | .cutoff => .lt (.reg .u) .q .address .pending
  | .address => .calc .u .add (.reg .src) (.reg .u) .child
  | .child => .load .h .bits (.reg .u) (.combine true)
  | .pending => .calc .h .add .zero .zero (.combine true)
  | .temp => .load .h .tmp (.reg .u) (.combine false)
  | .combine a => .calc .v (if a then .both else .either) (.reg .v) (.reg .h) (.link a)
  | .link a => .load .j .link (.reg .j) (.check a)
  | .ret true => .save .tmp (.reg .i) (.reg .v) (.inc true)
  | .ret false => .calc .u .add (.reg .dst) (.reg .i) .result
  | .result => .save .bits (.reg .u) (.reg .v) (.inc false)
  | .inc a => .calc .i .add (.reg .i) .one (.row a)
  | .endPass true => .jump (.beginPass false)
  | .endPass false => .jump .install
  | .install => .calc .j .sub .top .one .finish
  | .finish => .save .ids (.reg .j) .row .done
  | .done => .stop

abbrev cpu (a : Args) := machine a code
abbrev Config := State PC

theorem halt (a : Args) (z : Config) : (cpu a).halt z = true ↔ z.pc = .done := by
  obtain ⟨pc,f,m⟩ := z
  cases pc <;> simp [cpu,machine,code] <;> rename_i b <;> cases b <;> decide

end ATL.Complexity.NextCode
