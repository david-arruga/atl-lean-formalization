import ATL.Complexity.ATSReplayPath
import ATL.Complexity.ATSStackListing

/-! A physical deadline for a Boolean stack program. A spare input copy is
consumed one letter per seventeen ticks. The final block ends with an explicit
reject transition if the simulated program has not yet answered. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K : Type} (P : Program Q K Bool)

theorem frozen {x : State Q K Bool} {b : Bool} (h : P.answer x.control = some b)
    (t : Nat) : P.runFrom x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih,tick,h]

theorem stable {x y : State Q K Bool} {b : Bool} {t u : Nat}
    (h : P.Path x t y) (a : P.answer y.control = some b) (le : t ≤ u) :
    P.runFrom x u = y := by
  obtain ⟨i,hi,e⟩ := h
  rw [show u = i + (u-i) by omega,runFrom_add,e,frozen _ a]

theorem same_answer {x y z : State Q K Bool} {b c : Bool} {t u : Nat}
    (h : P.Path x t y) (a : P.answer y.control = some b)
    (k : P.Path x u z) (e : P.answer z.control = some c) : b = c := by
  have f := P.stable h a (Nat.le_max_left t u)
  rw [P.stable k e (Nat.le_max_right t u)] at f
  subst z
  exact Option.some.inj (a.symm.trans e)

abbrev Dial (Q : Type) := Option (Q × Fin 17)
abbrev Limited (Q K : Type) := State (Dial Q) (Option K) Bool

def limit : Program (Dial Q) (Option K) Bool where
  start := some (P.start,16)
  answer
    | none => some false
    | some (q,_) => P.answer q
  input
    | none => some id
    | some k => P.input k
  instruction q c :=
    match q with
    | none => (none,fun _ => .stay)
    | some (x,i) =>
      let v := P.instruction x (fun k => c (some k))
      if h : 0 < i.val then
        (some (v.1,⟨i.val-1,by omega⟩),fun
          | none => .stay
          | some k => v.2 k)
      else
        match c none with
        | none => (none,fun _ => .stay)
        | some _ => (some (v.1,16),fun
          | none => .pop
          | some k => v.2 k)

def wrap (x : State Q K Bool) (s : List Bool) (i : Fin 17) : Limited Q K :=
  ⟨some (x.control,i),fun | none => s | some k => x.stacks k⟩

theorem limit_initial (w : List Bool) :
    P.limit.initial w = wrap (P.initial w) w 16 := by
  simp only [initial,limit,wrap]
  congr 1
  funext k
  cases k
  · exact List.map_id w
  · rfl

variable {x : State Q K Bool} (live : P.answer x.control = none)
include live

theorem limit_step (s : List Bool) (i : Fin 17) (h : 0 < i.val) :
    P.limit.tick (wrap x s i) = wrap (P.tick x) s ⟨i.val-1,by omega⟩ := by
  simp only [tick,limit,wrap,live,dif_pos h]
  congr 1
  funext k
  cases k <;> rfl

theorem limit_next (b : Bool) (s : List Bool) :
    P.limit.tick (wrap x (b::s) 0) = wrap (P.tick x) s 16 := by
  simp only [tick,limit,wrap,live,tops,Fin.val_zero,dif_neg (Nat.lt_irrefl 0),
    List.head?_cons]
  congr 1
  funext k
  cases k <;> rfl

theorem limit_reject :
    P.limit.answer (P.limit.tick (wrap x [] 0)).control = some false := by
  simp only [tick,limit,wrap,live,tops,Fin.val_zero,dif_neg (Nat.lt_irrefl 0),List.head?_nil]

end ATL.Complexity.ATSStack.Program
