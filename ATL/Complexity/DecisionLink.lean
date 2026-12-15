import ATL.Complexity.TickPath

/-! Composition on a single decision tape. Both local answers may select
continuations. The transfer consumes no additional machine tick. -/
namespace ATL.Complexity.DecisionLink
open TickPath
variable {n m a : Nat} {t u : Nat} {b c : Bool} {i j l : Int}

abbrev Tape (a : Nat) := Int → Symbol a

def Call (M : Machine n a) (i : Int) (s : Tape a) (t : Nat) (b : Bool)
    (j : Int) (v : Tape a) : Prop :=
  ∃ q, Path M ⟨M.start,i,s⟩ t ⟨q,j,v⟩ ∧ M.answer q = some b

variable {s v w : Tape a} (M : Machine n a) (N : Machine m a)

def right (n : Nat) (q : Fin m) : Fin (n+m) := ⟨n+q.val,by omega⟩

def left (K : Bool → Fin m) (q : Fin n) : Fin (n+m) :=
  match M.answer q with
  | none => ⟨q.val,by omega⟩
  | some d => right n (K d)

def retarget (f : Fin n → Fin m) (cmd : Instruction n a) : Instruction m a :=
  ⟨f cmd.target,cmd.write,cmd.move⟩

def link (K : Bool → Fin m) : Machine (n+m) a where
  start := left M K M.start
  answer q := if h : q.val < n then none else N.answer ⟨q.val-n,by omega⟩
  transition q sym :=
    if h : q.val < n then retarget (left M K) (M.transition ⟨q.val,h⟩ sym)
    else retarget (right n) (N.transition ⟨q.val-n,by omega⟩ sym)

def rename (f : Fin n → Fin m) (x : Config n a) : Config m a := ⟨f x.control,x.head,x.tape⟩

def Embeds (f : Fin n → Fin m) : Prop :=
  ∀ x : Config n a, M.answer x.control = none →
    N.answer (f x.control) = none ∧ N.tick (rename f x) = rename f (M.tick x)

theorem first (K : Bool → Fin m) : Embeds M (link M N K) (left M K) := by
  intro x live
  simp only [Machine.tick,rename,link,left,live,dif_pos x.control.isLt,retarget]
  exact ⟨trivial,trivial⟩

theorem second (K : Bool → Fin m) : Embeds N (link M N K) (right n) := by
  intro x live
  have h : ¬ n+x.control.val < n := by omega
  simp only [Machine.tick,rename,link,right,dif_neg h,Nat.add_sub_cancel_left,live,retarget]
  exact ⟨trivial,trivial⟩

theorem answer (K : Bool → Fin m) (q : Fin m) :
    (link M N K).answer (right n q) = N.answer q := by
  simp [link,right,show ¬ n+q.val < n by omega]

variable {M N}

theorem transfer {f : Fin n → Fin m} {x y : Config n a}
    (sim : Embeds M N f) (p : Path M x t y) : Path N (rename f x) t (rename f y) := by
  induction p with
  | refl => exact .refl _
  | @cons x z t live _ ih =>
    obtain ⟨live',e⟩ := sim x live
    exact .cons live' (e.symm ▸ ih)

theorem dispatch {K : Bool → Fin m} (h : Call M i s t b j v)
    {q : Fin m} (go : Path N ⟨K b,j,v⟩ u ⟨q,l,w⟩) (last : N.answer q = some c) :
    Call (link M N K) i s (t+u) c l w := by
  obtain ⟨p,hp,e⟩ := h
  have a := transfer (first M N K) hp
  have eq : left M K p = right n (K b) := by simp [left,e]
  unfold rename at a
  dsimp only at a
  rw [eq] at a
  exact ⟨_,join a (transfer (second M N K) go),(answer ..).trans last⟩

theorem initial {bits : List Bool} (h : Call M 0 (Machine.initialTape bits) t b j v) :
    M.FirstHalt bits t b ∧ (M.run bits t).head = j ∧ (M.run bits t).tape = v := by
  obtain ⟨q,p,e⟩ := h
  obtain ⟨halt,run⟩ := TickPath.halt (w := bits) p e
  exact ⟨halt,by rw [run],by rw [run]⟩

end ATL.Complexity.DecisionLink
