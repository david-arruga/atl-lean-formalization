import ATL.Complexity.ATSPrintIndexDirectory

/-! Recover the row count from a retained table and extract the last
row in reverse order. A reversed frame starts with false and uses the
pairs true, bit for its payload. The leading false of the whole table
is discarded before the first reversal. -/
namespace ATL.Complexity.ATSPrintRows
open Encoding ATSStack ATSPrintIndex

inductive Track
  | src | work | temp | count | row
  deriving DecidableEq

instance : Listing Track where
  data := [.src,.work,.temp,.count,.row]
  mem x := by cases x <;> simp

inductive Control
  | boot | flip | scan (save : Bool) | bit (save : Bool) | copy | done
  deriving DecidableEq

instance : Listing Control where
  data := [.boot,.flip,.scan false,.scan true,.bit false,.bit true,.copy,.done]
  mem x := by
    cases x with
    | scan b | bit b => cases b <;> simp
    | _ => simp

def unary (n : Nat) := List.replicate n true

def initial (w : Word) : Stacks Track Bool := fun i => if i = .src then w else []

def op (q : Control) (s w t c r : Op Bool) : Control × Edits Track Bool :=
  (q,fun | .src => s | .work => w | .temp => t | .count => c | .row => r)

def program : Program Control Track Bool where
  start := .boot
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q x := match q with
    | .boot => op .flip .pop .stay .stay .stay .stay
    | .flip => match x .src with
      | some b => op .flip .pop (.push b) .stay .stay .stay
      | none => op (.scan false) .stay .stay .stay .stay .stay
    | .scan save => match x .work with
      | none => op .copy .stay .stay .stay .stay .stay
      | some false => op (.scan (x .count).isNone) .stay .pop .stay (.push true) .stay
      | some true => op (.bit save) .stay .pop .stay .stay .stay
    | .bit save => match x .work with
      | none => op .done .stay .stay .stay .stay .stay
      | some b => op (.scan save) .stay .pop (if save then .push b else .stay) .stay .stay
    | .copy => match x .temp with
      | none => op .done .stay .stay .stay .stay .stay
      | some b => op .copy .stay .stay .pop .stay (.push b)
    | .done => op .done .stay .stay .stay .stay .stay

abbrev Point := State Control Track Bool

def pos (q : Control) (s w t : Word) (c : Nat) (r : Word) : Point :=
  ⟨q,fun | .src => s | .work => w | .temp => t | .count => unary c | .row => r⟩

theorem single {x y : Point} (c : (program.tick x).control = y.control)
    (s : ∀ i, (program.tick x).stacks i = y.stacks i) : program.Path x 1 y := by
  apply Program.Path.step
  generalize program.tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

theorem flip (s w : Word) :
    program.Path (pos .flip s w [] 0 []) (s.length+1)
      (pos (.scan false) [] (s.reverse ++ w) [] 0 []) := by
  induction s generalizing w with
  | nil => exact single rfl (by intro k; cases k <;> rfl)
  | cons a s ih =>
    have step : program.Path (pos .flip (a::s) w [] 0 []) 1
        (pos .flip s (a::w) [] 0 []) := single rfl (by intro k; cases k <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

theorem copy (t r : Word) (c : Nat) :
    program.Path (pos .copy [] [] t c r) (t.length+1)
      (pos .done [] [] [] c (t.reverse ++ r)) := by
  induction t generalizing r with
  | nil => exact single rfl (by intro k; cases k <;> rfl)
  | cons a t ih =>
    have step : program.Path (pos .copy [] [] (a::t) c r) 1
        (pos .copy [] [] t c (a::r)) := single rfl (by intro k; cases k <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

def payload (v : Word) := v.flatMap (fun b => [true,b])

theorem letters (save : Bool) (v w t : Word) (c : Nat) :
    program.Path (pos (.scan save) [] (payload v ++ w) t c []) (2*v.length)
      (pos (.scan save) [] w (if save then v.reverse ++ t else t) c []) := by
  induction v generalizing t with
  | nil =>
    cases save <;> exact Program.Path.refl _
  | cons a v ih =>
    let z := payload v ++ w
    have fst : program.Path (pos (.scan save) [] (true::a::z) t c []) 1
        (pos (.bit save) [] (a::z) t c []) := single rfl (by intro k; cases k <;> rfl)
    have snd : program.Path (pos (.bit save) [] (a::z) t c []) 1
        (pos (.scan save) [] z (if save then a::t else t) c []) := by
      cases save <;> exact single rfl (by intro k; cases k <;> rfl)
    have h := (fst.trans snd).trans (ih (if save then a::t else t))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    cases save <;> exact h.mono (by omega)

def frames (vs : List Word) := vs.flatMap (fun v => (Frame.frame v).reverse)

theorem frame_cons (v : Word) (vs : List Word) :
    frames (v::vs) = false :: (payload v.reverse ++ frames vs) := by
  rw [frames,List.flatMap_cons,Frame.frame,List.reverse_append,List.reverse_flatMap]
  rfl

theorem frames_length (v : Word) (vs : List Word) :
    (frames (v::vs)).length = 2*v.length+1+(frames vs).length := by
  rw [frames,List.flatMap_cons,List.length_append,List.length_reverse,Frame.frame_length]
  rfl

theorem later (save : Bool) (vs : List Word) (t : Word) (c : Nat) :
    program.Path (pos (.scan save) [] (frames vs) t (c+1) []) ((frames vs).length+1)
      (pos .copy [] [] t (c+1+vs.length) []) := by
  induction vs generalizing c save with
  | nil => exact single rfl (by intro k; cases k <;> rfl)
  | cons v vs ih =>
    have step : program.Path (pos (.scan save) [] (false::(payload v.reverse ++ frames vs))
        t (c+1) []) 1
        (pos (.scan false) [] (payload v.reverse ++ frames vs) t (c+2) []) :=
      single rfl (by intro k; cases k <;> rfl)
    have h := (step.trans (letters false v.reverse (frames vs) t (c+2))).trans
      (ih false (c+1))
    rw [List.length_reverse] at h
    rw [frames_length,frame_cons,List.length_cons,show c+1+(vs.length+1) = c+2+vs.length by omega]
    exact h.mono (by omega)

theorem scan (v : Word) (vs : List Word) :
    program.Path (pos (.scan false) [] (frames (v::vs)) [] 0 []) ((frames (v::vs)).length+1)
      (pos .copy [] [] v (vs.length+1) []) := by
  have step : program.Path (pos (.scan false) [] (false::(payload v.reverse ++ frames vs))
      [] 0 []) 1 (pos (.scan true) [] (payload v.reverse ++ frames vs) [] 1 []) :=
    single rfl (by intro k; cases k <;> rfl)
  have h := step.trans (letters true v.reverse (frames vs) [] 1)
  simp only [if_true,List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have g := h.trans (later true vs v 0)
  rw [frames_length,frame_cons,show vs.length+1 = 0+1+vs.length by omega]
  exact g.mono (by omega)

theorem decode (s v : Word) (vs : List Word) (e : s.reverse = frames (v::vs)) :
    program.Path ⟨program.start,initial (false::s)⟩ (10*((false::s).length+1))
      (pos .done [] [] [] (vs.length+1) v.reverse) := by
  have p : program.Path ⟨program.start,initial (false::s)⟩ 1 (pos .flip s [] [] 0 []) :=
    single rfl (by intro k; cases k <;> rfl)
  have a := p.trans (flip s [])
  rw [List.append_nil,e] at a
  have h := (a.trans (scan v vs)).trans (copy v [] (vs.length+1))
  rw [List.append_nil] at h
  have l := congrArg List.length e
  rw [List.length_reverse,frames_length] at l
  exact h.mono (by rw [List.length_cons,frames_length]; omega)

variable {k p N : Nat} (f : Fin N → Listed.Row k p N)

def rows := ((List.finRange N).map f).reverse.map rowInput

theorem expansion :
    (Frame.stream rowInput ((List.finRange N).map f)).reverse = frames (rows f) := by
  rw [Frame.stream,List.reverse_flatMap,frames,rows,List.flatMap_map]
  rfl

theorem row_mem (x : Fin N) : rowInput (f x) ∈ rows f := by
  unfold rows
  exact List.mem_map.mpr ⟨f x,List.mem_reverse.mpr
    (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩),rfl⟩

theorem row_le (x : Fin N) : (rowInput (f x)).length ≤ (tableInput f).length := by
  obtain ⟨a,b,h⟩ := List.mem_iff_append.mp (row_mem f x)
  have l := congrArg List.length (expansion f)
  rw [List.length_reverse,h,frames,List.flatMap_append,List.flatMap_cons,
    List.length_append,List.length_append,List.length_reverse,Frame.frame_length] at l
  rw [tableInput,Prefix.input_length]
  omega

theorem path (h : 0 < N) :
    let P := program
    ∃ y x, P.Path ⟨P.start,initial (tableInput f)⟩ (10*((tableInput f).length+1)) y ∧
      P.answer y.control = some true ∧ y.stacks .count = unary N ∧
        y.stacks .row = (rowInput (f x)).reverse := by
  have l : (rows f).length = N := by simp [rows]
  cases e : rows f with
  | nil => rw [e,List.length_nil] at l; omega
  | cons v vs =>
    rw [e,List.length_cons] at l
    have mem : v ∈ rows f := by rw [e]; exact List.mem_cons_self
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp b)
    have t := decode _ _ _ ((expansion f).trans (congrArg frames e))
    exact ⟨_,i,t,rfl,congrArg unary l,rfl⟩

end ATL.Complexity.ATSPrintRows
