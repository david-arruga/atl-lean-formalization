import ATL.Complexity.ATSStackOracleTable

/-! A sweep changes the work tape independently of its continuation
label. Relabel an auxiliary deterministic trace by the control that
was selected at dispatch. No internal sweep transition can ask. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {Q K A I : Type} [Listing Q] [Listing K] [Listing A] [Listing I]
  (P : Table Q K A) (O : Word → Bool) (R : Program I K A)

abbrev Physical (Q K A : Type) [Listing Q] [Listing K] [Listing A] :=
  ATSOracleTape.State (count Q K A) (size (Column K A))
abbrev Model (I K A : Type) [Listing I] [Listing K] [Listing A] :=
  Config (size (PC I K A)) (size (Column K A))

def relabel (q : Q) : PC I K A → PC Q K A
  | .ready _ => .ready q
  | .scan _ es u v => .scan q es u v
  | .flush _ es v => .flush q es v
  | .back _ => .back q

def internal : PC I K A → Bool
  | .ready _ => false
  | _ => true

noncomputable section

def place (c : Model I K A) (u : Phase Q K A) (v : Word) : Physical Q K A :=
  ⟨⟨code u,c.head,c.tape⟩,v⟩

def lift (c : Model I K A) (q : Q) (v : Word) : Physical Q K A :=
  place c (.inl (relabel q (read c.control))) v

def adapt (q : Q) (i : Step I K A) : Cmd Q K A :=
  .ordinary ⟨code (.inl (relabel q (read i.target)) : Phase Q K A),i.write,i.move⟩ none

def request (z : Physical Q K A) : Option Word :=
  match ATSOracleTape.issue (compile P) z with
  | .query w _ => some w
  | _ => none

end

omit [Listing Q] [Listing I] in
theorem unpack (e : R.input = P.input) (x : Letter K A) :
    (plain P).unpack x = R.unpack x := by
  cases x <;> try rfl
  funext k
  simp only [Program.unpack,Program.fromBit,e,plain]

theorem adapt_internal (e : R.input = P.input) (q : Q) (p : PC I K A)
    (live : internal p = true) (x : Letter K A) :
    micro P (.inl (relabel q p)) x = adapt q (R.micro p x) := by
  cases p <;> cases x <;>
    simp [internal,micro,relabel,Program.micro,embed,adapt,go,unpack P R e] at *

theorem fixed_step (q : Q) (v : Word) (c : Model I K A) (u : Phase Q K A)
    (live : answer P u = none) (a : R.compile.answer c.control = none)
    (op : micro P u (c.tape c.head) = adapt q (R.compile.transition c.control (c.tape c.head))) :
    ATSOracleTape.tick (compile P) O (place c u v) = lift (R.compile.tick c) q v ∧
      request P (place c u v) = none := by
  have act : (compile P).instruction (code u) (c.tape c.head) =
      adapt q (R.compile.transition c.control (c.tape c.head)) := by
    change micro P (read (code u)) _ = _
    rw [read_code]; exact op
  have ans : (compile P).answer (code u) = none := by
    change answer P (read (code u)) = _
    rw [read_code]; exact live
  simp only [ATSOracleTape.tick,request,ATSOracleTape.issue,place,ans,act,adapt,
    Machine.tick,a,Option.toList_none,List.append_nil]
  exact ⟨rfl,trivial⟩

theorem internal_step (e : R.input = P.input) (q : Q) (v : Word) (c : Model I K A)
    (live : internal (read c.control : PC I K A) = true) :
    ATSOracleTape.tick (compile P) O (lift c q v) = lift (R.compile.tick c) q v ∧
      request P (lift c q v) = none := by
  apply fixed_step P O R
  · cases h : (read c.control : PC I K A) <;> simp [h,internal,relabel,answer] at *
  · change R.out (read c.control) = none
    cases h : (read c.control : PC I K A) <;> simp [h,internal,Program.out] at *
  · exact adapt_internal P R e q _ live _

theorem armed_step (e : R.input = P.input) (q : Q) (v : Word) (c : Model I K A)
    (i j : I) (es : Edits K A)
    (h : c.control = code (PC.ready (K := K) (A := A) i)) (live : R.answer i = none)
    (cmd : R.instruction i (R.unpack (c.tape c.head)) = (j,es)) :
    ATSOracleTape.tick (compile P) O (place c (armed q es) v) = lift (R.compile.tick c) q v ∧
      request P (place c (armed q es) v) = none := by
  apply fixed_step P O R _ _ _ _ rfl
  · rw [h]; simp only [Program.compile,read_code,Program.out,live]
  · rw [h]
    simp only [Program.compile,read_code,Program.micro,cmd,armed,micro,embed,adapt,go,
      relabel,unpack P R e]

end ATL.Complexity.ATSStack.Oracle
