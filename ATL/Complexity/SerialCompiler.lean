import ATL.Complexity.SerialTrace

/-! Finite coding of the live controls and the 18 work symbols. The code
numbers need not be canonical. Every traced transition is a machine tick. -/
namespace ATL.Complexity.Serial
open Transducer Encoding

private def digits : List (Option Bool) := [none,some false,some true]
def alphabet : List Ink :=
  [false,true].flatMap fun b => digits.flatMap fun x => digits.map fun y => ⟨b,x,y⟩

private theorem covers (c : Ink) : c ∈ alphabet := by
  obtain ⟨b,x,y⟩ := c
  have d (z : Option Bool) : z ∈ digits := by
    cases z with
    | none => decide
    | some a => cases a <;> decide
  exact List.mem_flatMap.mpr ⟨b,by cases b <;> decide,
    List.mem_flatMap.mpr ⟨x,d x,List.mem_map.mpr ⟨y,d y,rfl⟩⟩⟩

abbrev A := alphabet.length
noncomputable section
open Classical

def enc (c : Ink) : Symbol A :=
  if c = blank then .blank else .work (List.mem_iff_get.mp (covers c)).choose

def dec : Symbol A → Ink
  | .work i => alphabet.get i
  | _ => blank

theorem inverse (c : Ink) : dec (enc c) = c := by
  unfold enc
  split
  · subst c; rfl
  · exact (List.mem_iff_get.mp (covers c)).choose_spec

def states (p : Prog) := PC.boot p :: nodes p []
def number (p : Prog) (q : PC) : Fin (states p).length :=
  if h : q ∈ states p then (List.mem_iff_get.mp h).choose else ⟨0,by simp [states]⟩

theorem recover (p : Prog) {q : PC} (m : q ∈ states p) : (states p).get (number p q) = q := by
  rw [number,dif_pos m]
  exact (List.mem_iff_get.mp m).choose_spec

def compiler (p : Prog) : Transducer (states p).length A where
  start := number p (.boot p)
  halt q := final ((states p).get q)
  transition q a s :=
    let d := issue ((states p).get q) a (dec s)
    ⟨number p d.pc,d.im,enc d.act.write,d.act.move,d.act.emit⟩

variable {p : Prog} {w v : Word} {B : Nat} {x y : Site w}

def repr (p : Prog) (x : Site w) : Internal (states p).length A w :=
  ⟨number p x.pc,x.pos,x.j,fun j => enc (x.tape j)⟩

theorem tick {a : Order} (live : final x.pc = false) (m : x.pc ∈ states p)
    (e : issue x.pc (read w x.pos) (x.tape x.j) = a) :
    (compiler p).tick (repr p x) = (repr p (step x a),a.act.emit) := by
  subst a
  simp only [Transducer.tick,compiler,repr,recover p m,live,Bool.false_eq_true,
    if_false,inverse,step,put,apply_ite enc]

theorem exec (g : Trace (states p) B x y v) {d : Nat}
    (st : (compiler p).run w d = repr p x)
    (sp : (compiler p).space w d ≤ B+1)
    (pre : ∀ i < d, ¬ (compiler p).Halted w i) :
    ∃ t, (compiler p).run w t = repr p y ∧ (compiler p).space w t ≤ B+1 ∧
      (∀ i < t, ¬ (compiler p).Halted w i) ∧
      (compiler p).output w t = (compiler p).output w d ++ v := by
  induction g generalizing d with
  | @one x a live m e room =>
    have h := tick live m e
    have r : (compiler p).run w (d+1) = repr p (step x a) := by rw [run,st,h]
    refine ⟨d+1,r,?_,?_,?_⟩
    · rw [space,r]
      change max _ ((step x a).j+1) ≤ _; omega
    · intro i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
      · exact pre i l
      rw [Halted,st]; simp only [compiler,repr,recover p m,live,Bool.false_eq_true,not_false_eq_true]
    · rw [output,st,h]
  | join _ _ ih jh =>
    obtain ⟨t,r,b,f,o⟩ := ih st sp pre
    obtain ⟨u,s,c,g,a⟩ := jh r b f
    exact ⟨u,s,c,g,by rw [a,o,List.append_assoc]⟩

theorem sound {b : Bool} {s : State} (h : Run w B p (initial w) s b v) :
    ∃ t, (compiler p).FirstHalt w t ∧ (compiler p).space w t ≤ B+1 ∧
      (compiler p).output w t = v := by
  obtain ⟨i,_,g⟩ := h.trace (Nat.zero_le _) [] (first_here w)
  let x : Site w := ⟨.boot p,0,0,fun _ => blank⟩
  have boot : Trace (states p) B x (loc (.exec p []) (first w) (initial w)) [] := by
    have h₀ := Trace.one (L := states p) (B := B) (x := x) rfl
      (by simp [x,states]) (a := direct (.exec p []) blank .right) rfl (Nat.zero_le _)
    have sh : shift (0 : Position w) .right = first w := by apply Fin.ext; simp [shift,first]
    simpa [step,x,direct,move,sh,loc,initial,put] using h₀
  have start : (compiler p).run w 0 = repr p x := by
    simp [run,Transducer.initial,compiler,repr,x,enc]
  obtain ⟨t,r,sp,bef,out⟩ := exec (boot.join (g.lift (List.subset_cons_of_subset _ (by exact fun _ e => e))))
    start (by simp [space]) (by simp)
  have last : PC.ret b [] ∈ states p := List.mem_cons_of_mem _ (leave ..)
  exact ⟨t,⟨by rw [Halted,r]; simp only [compiler,repr,loc,recover p last,final],bef⟩,sp,out⟩

theorem logarithmic (p : Prog) (f : Word → Word) (c : Nat)
    (total : ∀ w : Word, ∃ B s b, B+1 ≤ c * (w.length+2).log2 ∧
      Run w B p (initial w) s b (f w)) : LogSpaceMap f := by
  refine ⟨_,_,compiler p,c,fun w => ?_⟩
  obtain ⟨_,_,_,le,h⟩ := total w
  obtain ⟨t,r,sp,out⟩ := sound h
  exact ⟨t,r,Nat.le_trans sp le,out⟩

end
end ATL.Complexity.Serial
