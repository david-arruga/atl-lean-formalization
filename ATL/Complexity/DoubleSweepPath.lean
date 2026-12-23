import ATL.Complexity.DoubleSweep

/-! Exact paths, including the fresh blank, the turnaround and the
return to cell zero. Raw bits and stored columns share the same proof. -/
namespace ATL.Complexity.DoubleSweep
open TapeView TickPath
variable {Q X Y : Type} {q x y : Nat}
variable (P : Program Q X Y) (C : Codes Q X Y q x y)

def store (a : X) := sym C (.inl a)

def pending (first : Bool) (l : Cells (x+(y+y))) (v : Pending Q X Y) :=
  view ((phases C).encode (ret v.state)) l
    (sym C (tag first v.mark) :: v.suffix.map (store C))

theorem return_one (v : Pending Q X Y) (l : Cells (x+(y+y))) (s : Symbol (x+(y+y))) :
    Path (machine P C) (pending C false (s::l) v) 1
      (view ((phases C).encode (ret (close P v).1)) l
        (s :: (close P v).2.map (store C))) := by
  unfold pending close
  simp only [List.map_cons]
  apply TapeView.left
  · rw [live]; rfl
  · rw [tick,read_sym]; rfl

theorem finish_one (v : Pending Q X Y) :
    Path (machine P C) (pending C true [] v) 1
      (view ((phases C).encode (out true (close P v).1)) []
        ((close P v).2.map (store C))) := by
  unfold pending close
  simp only [List.map_cons]
  apply TapeView.stay
  · rw [live]; rfl
  · rw [tick,read_sym]; rfl

theorem outward {A : Type} (g : A → X) (f : A → Symbol (x+(y+y)))
    (hf : ∀ a, read P C (f a) = some (.inl (g a)))
    (p : Q) (first : Bool) (l : Cells (x+(y+y))) (xs : List A)
    (ok : answer P (out first p) = none) :
    Path (machine P C) (view ((phases C).encode (out first p)) l (xs.map f ++ [.blank]))
      (2*xs.length+1) (pending C first l (sweep P p (xs.map g))) := by
  induction xs generalizing p first l with
  | nil =>
    change Path _ (view _ l [.blank]) 1 (view _ l [_])
    apply TapeView.stay
    · rw [live]; exact ok
    · rw [tick]; cases first <;> rfl
  | cons a xs ih =>
    let v := P.send p (g a)
    let s := sym C (tag first v.2)
    have one : Path (machine P C)
        (view ((phases C).encode (out first p)) l (f a :: (xs.map f ++ [.blank]))) 1
        (view ((phases C).encode (out false v.1)) (s::l) (xs.map f ++ [.blank])) := by
      apply TapeView.right
      · rw [live]; exact ok
      · rw [tick,hf]; cases first <;> rfl
    have mid := ih v.1 false (s::l) rfl
    have done := join (join one mid) (return_one P C (sweep P v.1 (xs.map g)) l s)
    rw [List.length_cons,show 2*(xs.length+1)+1 = 1+(2*xs.length+1)+1 by omega]
    exact done

theorem pad {a : Nat} (s : Cells a) : tape (s ++ [.blank]) = tape s := by
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases i.toNat - s.length <;> rfl

def ready (p : Q) (xs : List X) :=
  view ((phases C).encode (out true p)) [] (xs.map (store C))

theorem cycle {A : Type} (g : A → X) (f : A → Symbol (x+(y+y)))
    (hf : ∀ a, read P C (f a) = some (.inl (g a)))
    (p : Q) (xs : List A) (ok : P.answer p = none) :
    Path (machine P C) (view ((phases C).encode (out true p)) [] (xs.map f))
      (2*(xs.length+1)) (ready C (step P p (xs.map g)).1 (step P p (xs.map g)).2) := by
  have r := join (outward P C g f hf p true [] xs ok) (finish_one P C (sweep P p (xs.map g)))
  have e : view ((phases C).encode (out true p)) [] (xs.map f ++ [.blank]) =
      view ((phases C).encode (out true p)) [] (xs.map f) := by
    simp only [view,List.reverse_nil,List.nil_append,pad]
  rw [e,show 2*xs.length+1+1 = 2*(xs.length+1) by omega] at r
  exact r

theorem stored (p : Q) (xs : List X) (ok : P.answer p = none) :
    Path (machine P C) (ready C p xs) (2*(xs.length+1))
      (ready C (step P p xs).1 (step P p xs).2) :=
  by
    simpa only [List.map_id,ready] using cycle P C id (store C)
      (fun a => read_sym P C (.inl a)) p xs ok

theorem initial (w : List Bool) (ok : P.answer P.start = none) :
    Path (machine P C) ((machine P C).initial w) (2*(w.length+1))
      (ready C (step P P.start (w.map P.input)).1 (step P P.start (w.map P.input)).2) := by
  have r := cycle P C P.input Symbol.input (fun _ => rfl) P.start w ok
  have e : view ((phases C).encode (out true P.start)) [] (raw (x+(y+y)) w) =
      (machine P C).initial w := by
    simp only [view,List.reverse_nil,List.nil_append,TapeView.input]
    rfl
  rw [← e]
  exact r

end ATL.Complexity.DoubleSweep
