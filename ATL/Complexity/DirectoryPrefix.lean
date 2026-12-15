import ATL.Complexity.RowFields

/-! A decision machine through the first row's menu directory. The
returned suffix includes every successor, all later rows and the query. -/
namespace ATL.Complexity.DirectoryPrefix
open Encoding Block DecisionSeq TapeReader

variable {w r : Word}

def parse (w : Word) : Option Word := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (_,u) ← readIndex q.val c
  RowFields.parse k.val p.val u

theorem on_prefix (k p q : Positive) (s : Fin q.val) (r : Word) :
    parse (GamePrefix.word k p q s r) = RowFields.parse k.val p.val r := by
  simp [parse,GamePrefix.word,GameHeaders.bits,roundTrip,readIndex_putIndex]

theorem fails (h : GamePrefix.parse w = none) : parse w = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r e
  change parse w = some r at e
  simp only [parse,bind,Option.bind_eq_some_iff] at e
  obtain ⟨x,a,y,b,z,c,u,d,_⟩ := e
  have ok : GamePrefix.parse w = some u.2 := by
    simp only [GamePrefix.parse,bind,Option.bind_eq_some_iff]
    exact ⟨x,a,y,b,z,c,u,d,rfl⟩
  rw [h] at ok
  contradiction

def word (k p q : Positive) (s : Fin q.val) (v : Vector Bool p.val) (d : Menus k.val)
    (r : Word) := GamePrefix.word k p q s (v.toList ++ ((positive.seq k.val).bits d ++ r))

theorem exact_parse (w r : Word) :
    parse w = some r ↔ ∃ k p q s v d, w = word k p q s v d r := by
  constructor
  · intro h
    cases e : GamePrefix.parse w with
    | none => rw [fails e] at h; contradiction
    | some t =>
      obtain ⟨k,p,q,s,rfl⟩ := (GamePrefix.exact_parse ..).mp e
      rw [on_prefix] at h
      obtain ⟨v,d,rfl⟩ := (RowFields.fields_iff ..).mp h
      exact ⟨k,p,q,s,v,d,rfl⟩
  · rintro ⟨k,p,q,s,v,d,rfl⟩
    rw [word,on_prefix]
    exact (RowFields.fields_iff ..).mpr ⟨v,d,rfl⟩

theorem initial_read (k p q : Positive) (s : Fin q.val) (r : Word) :
    let w := GamePrefix.word k p q s r
    Reads GamePrefix.machine w 0 (some r) (16*(w.length+2)^2) := by
  obtain ⟨t,le,run⟩ := GamePrefix.success k p q s r
  let u := GamePrefix.word k p q s []
  have e : GamePrefix.word k p q s r = u ++ r := by
    simp [u,GamePrefix.word,GameHeaders.bits,← putIndex_append]
  have len : u.length = GamePrefix.cut k p q := by simp [u,GamePrefix.word_length]
  rw [← len] at run
  exact TapeReader.success e (Nat.zero_le _) (Nat.le_trans le (RowHandoff.quadratic _)) run

theorem fields (k p q : Positive) (s : Fin q.val) (r : Word) :
    let w := GamePrefix.word k p q s r
    Reads RowFields.machine w (w.length-r.length) (RowFields.parse k.val p.val r)
      (8*(w.length+2)^2) := by
  let g := positive.bits q ++ putIndex s []
  let a := positive.bits k ++ (positive.bits p ++ g)
  have e : GamePrefix.word k p q s r = a ++ r := by
    simp [a,g,GamePrefix.word,GameHeaders.bits,← putIndex_append]
  dsimp only
  rw [e,List.length_append,Nat.add_sub_cancel]
  simpa only [a,List.length_append] using RowFields.reads k p g r

abbrev machine := follow GamePrefix.machine RowFields.machine

theorem reads (w : Word) : Reads machine w 0 (parse w) (24*(w.length+2)^2) := by
  cases h : GamePrefix.parse w with
  | none =>
    rw [fails h]
    obtain ⟨t,le,j,v,p⟩ := GamePrefix.failure w h
    exact ⟨t,Nat.le_trans (Nat.le_trans le (RowHandoff.quadratic _))
      (Nat.mul_le_mul_right _ (by decide)),j,v,fail RowFields.machine p⟩
  | some r =>
    obtain ⟨k,p,q,s,rfl⟩ := (GamePrefix.exact_parse ..).mp h
    rw [on_prefix]
    have h := chain (f := RowFields.parse k.val p.val) (N := RowFields.machine)
      (C := 8*((GamePrefix.word k p q s r).length+2)^2) (initial_read k p q s r)
      (by intro u e; cases e; exact fields ..)
    rw [← Nat.add_mul] at h
    exact h

end ATL.Complexity.DirectoryPrefix
