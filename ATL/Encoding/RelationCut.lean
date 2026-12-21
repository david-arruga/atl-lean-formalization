import ATL.Encoding.RelationGatherTime

/-! Extract exactly one row of menus. The mask itself serves as the
player counter. The reversed row is the input expected by Layer.next. -/
namespace ATL.Encoding.Listed.Relation.VM.Cut
open Forward Stack MenuControl

inductive PC where
  | pick | field | restore | done
  deriving Repr, DecidableEq

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .pick,h => match h.menu with
    | none => (.restore,idle)
    | some b => (.field,{idle with menu := .pop,width := .push b})
  | .field,h =>
    let b := h.left.getD false
    (if b then .field else .pick,{idle with left := .pop,right := .push b})
  | .restore,h => match h.width with
    | none => (.done,idle)
    | some b => (.restore,{idle with width := .pop,menu := .push b})
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def st (p : PC) (m u l r : Word) : Local.State PC :=
  ⟨p,{uniform [] with menu := m, width := u, left := l, right := r}⟩

variable (m u l r : Word)

theorem field (n : Nat) :
    Local.run prog (n+1) (st .field m u (putHeader n l) r) =
      st .pick m u l (push (putHeader n []) r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (true::r)

variable {k : Nat}

theorem extract (d : Menus k) (hm : m.length = k) :
    Local.run prog ((input d).length+k+1) (st .pick m u (input d ++ l) r) =
      st .restore [] (push m u) l (push (input d) r) := by
  induction k generalizing m u r with
  | zero =>
    simp at hm
    subst m
    rfl
  | succ k ih =>
    cases m with
    | nil => contradiction
    | cons c m =>
      let n := (d 0).val
      let v := input (tailMenus d)
      have a := field m (c::u) (v ++ l) r n
      have e : input d = putHeader n [] ++ v := by rw [input_step,← putHeader_append]; rfl
      have p : push (c::m) u = push m (c::u) := by simp [push,List.append_assoc]
      rw [e,List.length_append,putHeader_length,List.length_nil,p,
        show n+1+0+v.length+(k+1)+1 = n+1+(v.length+k+1)+1 by omega,
        Local.run,push_append,List.append_assoc,← putHeader_append,List.nil_append,Local.add]
      change Local.run prog _ (Local.run prog (n+1) (st .field m (c::u) (putHeader n (v ++ l)) r)) = _
      rw [a]
      exact ih m (c::u) _ _ (Nat.succ.inj hm)

theorem restore :
    Local.run prog u.length (st .restore m u l r) = st .restore (push u m) [] l r := by
  induction u generalizing m with
  | nil => rfl
  | cons c u ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::m)

def time (d : Menus k) := (input d).length+k+1+k+1

theorem first (d : Menus k) (hm : m.length = k) :
    let a := st .pick m [] (input d ++ l) []
    Local.run prog (time d) a = st .done m [] l (input d).reverse ∧
    ∀ j, prog.final (Local.run prog j a).pc = true ↔ time d ≤ j := by
  have g := extract m [] l [] d hm
  have a := restore [] m.reverse l (input d).reverse
  simp only [push,List.append_nil,List.length_reverse,List.reverse_reverse,hm] at g a
  rw [time]
  exact Local.halt prog (by rw [Local.add _ _ k,g,a]) rfl rfl rfl

end ATL.Encoding.Listed.Relation.VM.Cut
