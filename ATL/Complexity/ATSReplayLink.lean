import ATL.Complexity.ATSReplayPrefix
import ATL.Complexity.ATSReplayEngine
import ATL.Complexity.ATSReplayJoin
import ATL.Complexity.ATSReplayAlphabet
import ATL.Complexity.ATSReplaySATRuns

/-! A physical link from the seven replay stacks to the SAT leaf. The two
copies of the current question are filled on the same ticks as its reversal.
Terminal bits bypass SAT, including true bits. -/
namespace ATL.Complexity.ATSOracleTape.Engine
open Encoding ATSStack
variable {n a : Nat} (T : Table n a)

def leaf (a : Nat) := ATSReplaySAT.program.recode (Symbol.input (extra:=a)) bit

def taps (j : ATSReplaySAT.K) : Option Track :=
  match ATSReplaySAT.init j with
  | none => none
  | some false => some .query
  | some true => some .cert

def pair := (program T).join (leaf a) forward taps

def entry {n a : Nat} (w : Word) (t : Nat) (prior z : Word) :=
  Program.before ATSReplaySAT.Q taps (loaded (n:=n) (a:=a) w t prior z)

theorem load_leaf (s : Stacks Track (Symbol a)) {q z : Word}
    (hq : s .query = q.map .input) (hz : s .cert = z.map .input) :
    (leaf a).enter taps s = (ATSReplaySAT.entry q z).recode (Symbol.input (extra:=a)) := by
  simp only [Program.enter,ATSStack.State.recode,ATSReplaySAT.entry,leaf,Program.recode]
  congr 1
  funext k
  simp only [Program.route,taps]
  cases ATSReplaySAT.init k with
  | none => rfl
  | some b =>
    cases b
    · exact hq
    · exact hz

theorem leaf_path (s : Stacks Track (Symbol a)) {q z : Word}
    (hq : s .query = q.map .input) (hz : s .cert = z.map .input) :
    ∃ x, (leaf a).Path ((leaf a).enter taps s) (64*(q.length+1)^2) x ∧
      (leaf a).answer x.control = some (ATSSAT.check q (z.take q.length)).out := by
  obtain ⟨i,hi,e⟩ := ATSReplaySAT.answer q z
  rw [load_leaf s hq hz]
  refine ⟨(ATSReplaySAT.program.runFrom (ATSReplaySAT.entry q z) i).recode Symbol.input,⟨i,hi,?_⟩,?_⟩
  · exact Program.recode_runFrom _ bit _ (fun _ => rfl) _ _
  · exact e

def charge (t : Nat) := 2*t+3+64*(t+1)^2

theorem join_runs (w : Word) (t : Nat) (prior z : Word) :
    ∃ x, (pair T).Path (entry (n:=n) (a:=a) w t prior z) (charge t) x ∧
      (pair T).answer x.control =
        some ((Frame.drive T t (Frame.initial T w) prior).check z) := by
  obtain ⟨y,h,e⟩ := runs T w t prior z
  cases eq : Frame.drive T t (Frame.initial T w) prior with
  | done b =>
    rw [eq] at e
    change y.control = _ at e
    refine ⟨_,((program T).join_path (leaf a) forward taps h).mono
      (by unfold charge; omega),?_⟩
    change Program.stopOrPass forward y.control (answer y.control) = _
    rw [e]
    cases b <;> rfl
  | test q =>
    rw [eq] at e
    obtain ⟨endq,hq,hz⟩ := e
    obtain ⟨x,path,ok⟩ := leaf_path _ hq hz
    have le := Frame.query_size T eq
    simp only [Frame.initial,List.length_nil,Nat.zero_add] at le
    have p : (q.length+1)^2 ≤ (t+1)^2 := Nat.pow_le_pow_left (by omega) _
    have v := (program T).join_continue (leaf a) forward taps h
      (by rw [endq]; rfl) (by rw [endq]; rfl) path
    exact ⟨_,v.mono (by unfold charge; omega),ok⟩

end ATL.Complexity.ATSOracleTape.Engine
