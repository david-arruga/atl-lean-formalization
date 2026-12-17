import ATL.Complexity.SATSpan

/-! A single head moves across the actual closure table. One finite
transition updates the zero to four bits stored at the current cell. -/
namespace ATL.Complexity.SATSparseCarry
open Encoding SATCanvas SATSpan SATMaskCounter DecisionLink TickPath

def machine : Machine 6 space where
  start := 0
  answer q := if q.val < 4 then none else some (q == 5)
  transition q z :=
    let cell := TrackProduct.read 16 SATStamp.size z
    let stop := data cell.2 == .blank
    if q == 0 then ⟨1,z,.right⟩
    else if q == 1 then
      if stop then ⟨2,z,.left⟩ else ⟨1,z,.right⟩
    else if stop then ⟨halt (q == 2),z,.stay⟩
    else
      let v := SATChunk.add (q == 2) (SATChunk.unpack (room cell.2) cell.1)
      ⟨state v.1,TrackProduct.pack (SATChunk.pack v.2) cell.2,.left⟩

theorem update (s : Base) (a : Ink) (i : Int) (h : data (s i) ≠ .blank)
    (w : Word) (len : w.length = room (s i)) (z : a i = SATChunk.pack w) (c : Bool) :
    let v := SATChunk.add c w
    Path machine ⟨state c,i,board s a⟩ 1
      ⟨state v.1,i-1,board s (put a i (SATChunk.pack v.2))⟩ := by
  have inv := SATChunk.inverse w (by rw [len]; exact limit _)
  rw [len] at inv
  have cmd : machine.transition (state c) (board s a i) =
      ⟨state (SATChunk.add c w).1,TrackProduct.pack (SATChunk.pack (SATChunk.add c w).2) (s i),
        .left⟩ := by
    cases c <;> simp [machine,state,board,TrackProduct.tape,TrackProduct.unpack,h,z,inv]
  have live : machine.answer (state c) = none := by cases c <;> rfl
  have e : machine.tick ⟨state c,i,board s a⟩ =
      ⟨state (SATChunk.add c w).1,i-1,board s (put a i (SATChunk.pack (SATChunk.add c w).2))⟩ := by
    simp only [Machine.tick,live,cmd,Motion.offset,Int.sub_eq_add_neg]
    congr 1
    funext j
    simp only [board,TrackProduct.tape,put]
    split <;> simp_all
  dsimp only
  rw [← e]
  exact step live

theorem sweep (s : Base) (i : Int) (n : Nat) (span : Span s i n)
    (a : Ink) (w : Word) (len : w.length = slots s i n) :
    Path machine ⟨1,i,board s (paint s i n w a)⟩ (2*n+1)
      ⟨state (bump w).1,i-1,board s (paint s i n (bump w).2 a)⟩ := by
  induction n generalizing i a w with
  | zero =>
    simp [slots] at len
    subst w
    have e : data (s i) = .blank := by simpa using span.1
    exact InputCursor.unchanged (m := .left) rfl rfl
      (by simp [machine,board,TrackProduct.tape,TrackProduct.unpack,e,bump,state])
  | succ n ih =>
    have here := span.2 i (by omega) (by omega)
    have rest : Span s (i+1) n := by
      unfold Span
      rw [show i+1+n = i+↑(n+1 : Nat) by omega]
      exact ⟨span.1,fun j lo => span.2 j (by omega)⟩
    let k := room (s i)
    let u := w.take k
    let v := w.drop k
    have eq : w = u ++ v := (List.take_append_drop k w).symm
    rw [slots] at len
    have hu : u.length = k := by simp [u,k,len]
    have hv : v.length = slots s (i+1) n := by simp [v,k,len]
    let a' := put a i (SATChunk.pack u)
    let b := paint s (i+1) n (bump v).2 a'
    have hit : b i = SATChunk.pack u := by
      unfold b
      rw [before _ _ _ _ _ _ (by omega)]
      simp [a',put]
    have go : Path machine ⟨1,i,board s (paint s i (n+1) w a)⟩ 1
        ⟨1,i+1,board s (paint s i (n+1) w a)⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl
        (by simp [machine,board,TrackProduct.tape,TrackProduct.unpack,here])
    have mid := ih (i+1) rest a' v hv
    rw [show i+1-1 = i by omega] at mid
    have endRun := update s b i here u hu hit (bump v).1
    have run := join (join go mid) endRun
    have len' : (SATChunk.add (bump v).1 u).2.length = room (s i) := by
      unfold SATChunk.add
      split <;> simp [SATChunk.width,hu,k]
    have out := congrArg bump eq
    rw [SATChunk.split] at out
    rw [out,paint,paint,
      ← len',List.take_left,List.drop_left,len',show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    dsimp only [b,a'] at run
    rw [overwrite s _ _ _ a i (by omega)] at run
    exact run

end ATL.Complexity.SATSparseCarry
