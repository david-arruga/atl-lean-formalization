import ATL.Encoding.ArrivalCommonRadixSeek

/-! The shared field is now selected, compiled and returned on the
physical output tape. No chosen player or prepared factors are supplied. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Seek
open Setup

variable {k : Nat} (d : Menus k) (b n : Nat) (u v : Word)

def boot (m : Word) (k b n : Nat) (v : Word) :=
  st .look m [] 0 k b (indexWidth n) v

def ready (m v : Word) := st .ready m [] 0 0 0 0 v
def result (m v : Word) := st .done m [] 0 0 0 0 v

def pick := (List.finRange k).find? fun a => (d a).val == 1

def beforeReturn :=
  match pick d with
  | none => missTime (radices d) b (indexWidth n)
  | some a => hitTime ((radices d).take a.val) + (Select.steps (Source.operands d a 0 b n)+1)

theorem ordered :
    radices d = (List.finRange k).map (fun a => (d a).val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [radices,List.finRange_succ,List.map_cons,List.map_map,ih]
    rfl

theorem absent (h : pick d = none) : ∀ r ∈ radices d, 2 ≤ r := by
  rw [ordered]
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have ne := List.find?_eq_none.mp h a ha
  have pos := (d a).property
  simp at ne
  omega

theorem present (a : Fin k) (h : pick d = some a) :
    (d a).val = 1 ∧ ∀ r ∈ (radices d).take a.val, 2 ≤ r := by
  obtain ⟨one,l,t,e,f⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨by simpa using one,?_⟩
  have g : l.length < (List.finRange k).length := by rw [e]; simp
  have w := List.getElem_finRange g
  have eq : (List.finRange k)[l.length] = a := by simp [e]
  rw [eq] at w
  have len : a.val = l.length := congrArg Fin.val w
  rw [ordered,e,len,List.map_append,← List.length_map (f := fun i => (d i).val) (as := l),
    List.take_left]
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have ne := f i hi
  have pos := (d i).property
  simp at ne
  omega

theorem called (a : Fin k) (h : pick d = some a) :
    Local.run prog (hitTime ((radices d).take a.val))
      (boot (Source.headers (radices d) ++ u) k b n v) =
      embed (Select.boot (Source.operands d a 0 b n) u v) := by
  obtain ⟨one,ok⟩ := present d a h
  let l := (radices d).take a.val
  let t := (radices d).drop (a.val+1)
  have e : Source.headers (radices d) ++ u =
      Source.headers l ++ true::false::(Source.headers t ++ u) := by
    have e' : radices d = l ++ (d a).val :: t := Source.cut d a
    rw [e',one]
    simp [Source.headers,putHeader,List.append_assoc]
  have len : l.length = a.val := by
    simp [l,Select.count,Nat.min_eq_left (Nat.le_of_lt a.isLt)]
  have g := hit (Source.headers t ++ u) (k-(a.val+1)) b (indexWidth n) v l ok
  rw [show l.length + (k-(a.val+1)+1) = k by omega,← e,len] at g
  rw [← Select.start_eq]
  exact g

theorem compiled :
    Local.run prog (beforeReturn d b n)
      (boot (Source.headers (radices d) ++ u) k b n v) =
      ready (Source.headers (radices d) ++ u) (Source.shared d b n ++ v) := by
  unfold beforeReturn Source.shared
  change _ = ready _ ((match pick d with
    | none => Source.copy [false]
    | some a => Source.frame (Source.operands d a 0 b n)) ++ v)
  cases h : pick d with
  | none =>
    have g := miss u b (indexWidth n) v (radices d) (absent d h)
    rw [Select.count] at g
    exact g
  | some a =>
    have g := Select.complete (Source.operands d a 0 b n) u v
    rw [Select.src,Select.raw_eq] at g
    dsimp only
    rw [Local.add,called d b n u v a h,Local.add,
      Local.segment Select.prog prog embed link g]
    rfl

def steps := beforeReturn d b n + 1

theorem ledger :
    steps d b n =
      match pick d with
      | none => 2*(Source.headers (radices d)).length + k + b + indexWidth n + 7
      | some a => 2*(Source.headers ((radices d).take a.val)).length +
          Select.steps (Source.operands d a 0 b n) + 7 := by
  unfold steps beforeReturn
  cases pick d <;> simp only [missTime,hitTime,Select.count] <;> omega

theorem complete :
    let m := Source.headers (radices d) ++ u
    let z := boot m k b n v
    Local.run prog (steps d b n) z = result m (Source.shared d b n ++ v) ∧
    ∀ t, prog.final (Local.run prog t z).pc = true ↔ steps d b n ≤ t := by
  intro m z
  apply Local.halt prog (y := ready m (Source.shared d b n ++ v))
  · exact compiled d b n u v
  · rfl
  · rfl
  · rfl

theorem physical (x : GameInput) (s : State x) (tail continuation : Word) :
    let t := 2*steps (x.rows s).menus (Direct.base x s) x.game.copies.length
    let m := Select.input x s tail
    let z := Local.install (boot m x.players.val (Direct.base x s) x.game.copies.length continuation)
    Local.after prog t z =
      Local.install (result m ((RadixRow.shared x s).flatMap RadixRow.code ++ continuation)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have h := Local.physical prog (complete (x.rows s).menus (Direct.base x s)
    x.game.copies.length (Source.rest (x.rows s) tail) continuation)
  simp only [Select.input_eq,← Source.shared_eq]
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Seek
