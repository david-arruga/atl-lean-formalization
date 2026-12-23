import ATL.Encoding.ArrivalCommonTravel

/-! Exact minimum for destination commands when the complete answer is
known in advance. This is a geometric optimum, with no charge for deciding
what to write. It does not give a new uniform translation algorithm. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical

def distance (w : Word) := max (min 1 w.length) (2 * w.length - 2)

namespace Travel

theorem lower {n : Nat} {w : Word} (h : Travel (place []) n (located w 0)) :
    distance w ≤ n := by
  have b := h.round_trip
  unfold distance
  cases n with
  | succ n => omega
  | zero =>
    have e : (located w 0).cells 0 = none := by
      have same {x y : Physical.Tape} (a : Travel x 0 y) : y = x := by cases a; rfl
      rw [same h]
      rfl
    cases w with
    | nil => decide
    | cons b l => simp [located,content] at e

theorem outward (x : Word) : Travel (place []) x.length (next x) := by
  have h := run_dest x.length ⟨.copy,place x,next []⟩
  rw [copy,List.nil_append] at h
  have blank : next [] = place [] := by
    simp [next,located,place]
    funext j; simp [content,cells]
  change Travel (next []) x.length (next x) at h
  rwa [blank] at h

theorem retreat (x : Word) (n : Nat) : Travel (located x n) n (located x 0) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h := (Travel.refl (x := located x (n+1 : Nat))).push
      ⟨Physical.scan (located x (n+1 : Nat)),.left⟩
    rw [slide,Complexity.Motion.offset,show ((n+1 : Nat) : Int) + (-1) = n by omega] at h
    have t := h.trans ih
    rwa [Nat.zero_add,Nat.add_comm 1 n] at t

theorem turn (x : Word) (b : Bool) (m : Complexity.Motion) :
    move (next x) ⟨some b,m⟩ = located (x ++ [b]) ((x.length : Int)+m.offset) := by
  have h := congrArg Physical.Tape.cells (append x b)
  exact congrArg (Physical.Tape.mk _) h

theorem attainable (w : Word) : Travel (place []) (distance w) (located w 0) := by
  rw [← List.reverse_reverse w]
  cases w.reverse with
  | nil =>
    have h := outward []
    exact h
  | cons b l =>
    rw [List.reverse_cons]
    let x := l.reverse
    change Travel (place []) (distance (x ++ [b])) (located (x ++ [b]) 0)
    cases len : x.length with
    | zero =>
      have p := (outward x).push ⟨some b,.stay⟩
      rw [turn,Complexity.Motion.offset,show (x.length : Int) + 0 = 0 by omega] at p
      rw [show distance (x ++ [b]) = x.length+1 by simp [distance,len]]; exact p
    | succ n =>
      have p := (outward x).push ⟨some b,.left⟩
      rw [turn,Complexity.Motion.offset,show (x.length : Int) + (-1) = n by omega] at p
      rw [show distance (x ++ [b]) = x.length+1+n by
        simp only [distance,List.length_append,List.length_singleton]; omega]
      exact p.trans (retreat _ n)

end Travel
end ATL.Encoding.Listed.Forward.Common.LinearOutput
