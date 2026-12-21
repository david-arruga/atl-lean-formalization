import ATL.Encoding.ArrivalStackEncoding

/-! The inner control is realized one tick at a time, including the
failure branch of the private cache reader. -/
namespace ATL.Encoding.Listed.Forward.Stack
open MenuControl.State
variable (s o : Word) (n : Nat)

theorem body_tick (l r : Word) (q : Head.Query) (w z : Nat) (y : Head.Sink) (b : Bool) :
    tick rule (inner s n o (.body l (b::r) q w (z+1) y)) =
      inner s n o (.body (b::l) r (Head.feed q b) w z y) := by
  obtain ⟨a,i,u,v,f⟩ := q
  cases f with
  | some _ => rfl
  | none =>
    cases a with
    | succ a => cases b <;> rfl
    | zero => cases b <;> cases i <;> rfl

theorem transfer (x : Head.State) (m : Config) (h : sim (invoke s n x o) m) :
    sim (MenuControl.step (invoke s n x o)) (tick rule m) := by
  cases x with
  | header l r q w z y =>
    obtain ⟨rfl,hq⟩ := h
    obtain ⟨a,i,u,v,f⟩ := q
    change u = 0 ∧ v = 0 ∧ f = none at hq
    obtain ⟨rfl,rfl,rfl⟩ := hq
    cases r with
    | nil =>
      cases z
      · exact ⟨rfl,rfl,rfl,rfl⟩
      · rfl
    | cons b r =>
      cases b
      · exact ⟨rfl,trivial⟩
      · exact ⟨rfl,rfl,rfl,rfl⟩
  | body l r q w z y =>
    obtain ⟨rfl,_⟩ := h
    cases z with
    | zero =>
      obtain ⟨a,i,u,v,f⟩ := q
      cases f with
      | none => exact ⟨rfl,trivial⟩
      | some b => cases b <;> exact ⟨rfl,trivial⟩
    | succ z =>
      cases r with
      | nil => rfl
      | cons b r => exact ⟨body_tick _ _ _ _ _ _ _ _ _ _,trivial⟩
  | tag l r q w t y =>
    obtain ⟨rfl,_⟩ := h
    cases w with
    | zero => exact ⟨rfl,trivial⟩
    | succ w =>
      cases r with
      | nil => rfl
      | cons b r =>
        obtain ⟨a,i,u,v,f⟩ := q
        cases f with
        | none => exact ⟨rfl,trivial⟩
        | some e => cases e <;> exact ⟨rfl,trivial⟩
  | reset l r q w t y =>
    obtain ⟨rfl,_⟩ := h
    cases t with
    | succ _ => exact ⟨rfl,trivial⟩
    | zero =>
      obtain ⟨a,i,u,v,f⟩ := q
      cases u with
      | succ _ => exact ⟨rfl,trivial⟩
      | zero =>
        cases v
        · exact ⟨rfl,rfl,rfl,rfl⟩
        · exact ⟨rfl,trivial⟩
  | rewind l r q w y =>
    obtain ⟨rfl,hq⟩ := h
    cases l <;> exact ⟨rfl,hq⟩
  | done r q w y =>
    obtain ⟨rfl,hq⟩ := h
    obtain ⟨a,i,u,v,f⟩ := q
    change u = 0 ∧ v = 0 ∧ f = none at hq
    obtain ⟨rfl,rfl,rfl⟩ := hq
    rfl
  | fault =>
    change m.cpu.mode = .fault at h
    change (tick rule m).cpu.mode = .fault
    simp [tick,rule,h]

end ATL.Encoding.Listed.Forward.Stack
