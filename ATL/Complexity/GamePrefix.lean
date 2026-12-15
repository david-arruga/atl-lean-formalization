import ATL.Complexity.StartIndex

/-! A one-tape prefix decision for the explicit game encoding. The
unconsumed suffix starts at the first state label, even when malformed. -/
namespace ATL.Complexity.GamePrefix
open Encoding Block DecisionLink DecisionSeq GameHeaders

def parse (w : Word) : Option Word := do
  let (_,a) ← positive.read w
  let (_,b) ← positive.read a
  let (q,c) ← positive.read b
  let (_,r) ← readIndex q.val c
  some r

def word (k p q : Positive) (s : Fin q.val) (r : Word) := bits k p q (putIndex s r)
def cut (k p q : Positive) := consumed k p q + indexWidth q.val

theorem on_headers (k p q : Positive) (w : Word) :
    parse (bits k p q w) = (readIndex q.val w).map Prod.snd := by
  simp [parse,GameHeaders.bits,roundTrip]
  cases readIndex q.val w <;> rfl

theorem parsed (k p q : Positive) (s : Fin q.val) (r : Word) :
    parse (word k p q s r) = some r := by
  rw [word,on_headers,readIndex_putIndex]; rfl

theorem exact_parse (w r : Word) :
    parse w = some r ↔ ∃ k p q s, w = word k p q s r := by
  constructor
  · simp only [parse,bind,Option.bind_eq_some_iff,Option.some.injEq]
    rintro ⟨⟨k,u⟩,h,⟨p,v⟩,g,⟨q,t⟩,f,⟨s,a⟩,d,e⟩
    dsimp only at g f d e
    rw [(positive.exactRead ..).mp h,(positive.exactRead ..).mp g,
      (positive.exactRead ..).mp f,(readIndex_iff ..).mp d,e]
    exact ⟨k,p,q,s,rfl⟩
  · rintro ⟨k,p,q,s,rfl⟩
    exact parsed ..

theorem word_length (k p q : Positive) (s : Fin q.val) (r : Word) :
    (word k p q s r).length = cut k p q+r.length := by
  rw [word,length,putIndex_length,cut,Nat.add_assoc]

abbrev machine := follow (GameHeaders.machine 3) StartIndex.scanner
def limit (n : Nat) := n+1+StartIndex.total n

theorem success (k p q : Positive) (s : Fin q.val) (r : Word) :
    let w := word k p q s r
    let tape := Machine.initialTape (a := 3) w
    ∃ t ≤ limit w.length, Call machine 0 tape t true (cut k p q) tape := by
  have eq : putIndex s [] ++ r = putIndex s r := by rw [← putIndex_append]; rfl
  obtain ⟨t,le,run⟩ := StartIndex.full_field k p q (putIndex s []) r (by simp [putIndex_length])
  rw [eq] at le run
  rw [readIndex_putIndex,putIndex_length,List.length_nil] at run
  have both := pass (advance 3 k p q (putIndex s r)).1 run
  have len := word_length k p q s r
  have bound : consumed k p q ≤ (word k p q s r).length+1 := by unfold cut at len; omega
  refine ⟨consumed k p q+t,Nat.add_le_add bound le,?_⟩
  rw [cut,Int.natCast_add]
  exact both

theorem failure (w : Word) (bad : parse w = none) :
    ∃ t ≤ limit w.length, ∃ j v, Call machine 0 (Machine.initialTape w) t false j v := by
  cases h : HeaderSequence.read 3 w with
  | none =>
    obtain ⟨t,_,le,run⟩ := HeaderSequence.failure (InputCursor.start 3 w) h
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),_,_,fail _ run⟩
  | some r =>
    obtain ⟨k,p,q,rfl⟩ := exact_read.mp h
    rw [on_headers,Option.map_eq_none_iff] at bad
    have bound : consumed k p q ≤ (bits k p q r).length+1 := by rw [length]; omega
    have first := (advance 3 k p q r).1
    by_cases ok : indexWidth q.val ≤ r.length
    · obtain ⟨t,le,run⟩ := StartIndex.full_field k p q (r.take (indexWidth q.val))
        (r.drop (indexWidth q.val)) (by simp [Nat.min_eq_left ok])
      rw [List.take_append_drop] at le run
      rw [bad] at run
      exact ⟨_,Nat.add_le_add bound le,_,_,pass first run⟩
    · obtain ⟨t,le,j,v,run⟩ := WidthCheck.prepare_short k p q r (by omega)
      have bound' : t ≤ StartIndex.total (bits k p q r).length :=
        Nat.le_trans le (Nat.le_add_left ..)
      exact ⟨_,Nat.add_le_add bound bound',j,v,
        pass first (fail WidthCheck.scanner (fail CompareControl.compareTM run))⟩

end ATL.Complexity.GamePrefix
