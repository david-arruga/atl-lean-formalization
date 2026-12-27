import ATL.Complexity.ATSPairSAT

/-! Exact stack traces for legal pairs. The reader also halts on
every other input, before control reaches the suffix verifier. -/
namespace ATL.Complexity.ATSPairSAT
open Encoding ATSStack ATSVerifier.Family

theorem header (m n : Nat) (u : Word) :
    reader.Path (state .header m (putHeader n u)) (n+1) (state .take (m+n) u) := by
  induction n generalizing m with
  | zero => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega]
    refine ((Program.Path.step ?_).trans (ih (m+1))).mono (by omega)
    apply same; rfl; intro i; cases i <;> rfl

theorem no_header (m : Nat) (u : Word) (e : readHeader u = none) :
    ∃ y, reader.Path (state .header m u) (u.length+1) y ∧ y.control = .bad := by
  induction u generalizing m with
  | nil => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b u ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at e
      obtain ⟨y,h,g⟩ := ih (m+1) e
      refine ⟨_,((Program.Path.step ?_).trans h).mono (by simp [Nat.add_comm]),g⟩
      apply same; rfl; intro i; cases i <;> rfl

theorem take (w u v : Word) :
    reader.Path (state .take w.length (w ++ u) v) (w.length+1)
      (state .flip 0 u (w.reverse ++ v)) := by
  induction w generalizing v with
  | nil => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::v))).mono (by simp [Nat.add_comm])
    apply same; rfl; intro i; cases i <;> rfl

theorem no_payload (n : Nat) (u v : Word) (e : u.length < n) :
    ∃ y, reader.Path (state .take n u v) (u.length+1) y ∧ y.control = .bad := by
  induction u generalizing v n with
  | nil =>
    cases n with
    | zero => omega
    | succ => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b u ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at e
      obtain ⟨y,h,g⟩ := ih n (b::v) (by omega)
      refine ⟨_,((Program.Path.step ?_).trans h).mono (by simp [Nat.add_comm]),g⟩
      apply same; rfl; intro i; cases i <;> rfl

theorem flip (u v w : Word) :
    reader.Path (state .flip 0 u v w) (v.length+1)
      (state .done 0 u [] (v.reverse ++ w)) := by
  induction v generalizing w with
  | nil => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::w))).mono (by simp [Nat.add_comm])
    apply same; rfl; intro i; cases i <;> rfl

theorem on_pair (w z : Word) :
    reader.Path (reader.initial (pair w z)) (3*(w.length+1)) (state .done 0 z [] w) := by
  have a := header 0 w.length (w ++ z)
  have b := take w z []
  have c := flip z w.reverse []
  rw [Nat.zero_add] at a
  rw [List.append_nil] at b
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  rw [start,pair]
  exact ((a.trans b).trans c).mono (by omega)

theorem on_failure (u : Word) (e : splitPair u = none) :
    ∃ y, reader.Path (reader.initial u) (u.length+1) y ∧ y.control = .bad := by
  rw [start]
  cases h : readHeader u with
  | none => exact no_header 0 u h
  | some x =>
    obtain ⟨n,v⟩ := x
    have l : v.length < n := by
      apply Nat.lt_of_not_ge
      intro g
      simp [splitPair,h,g] at e
    obtain ⟨y,b,r⟩ := no_payload n v [] l
    have a := header 0 n v
    rw [Nat.zero_add] at a
    rw [(readHeader_iff ..).mp h,putHeader_length]
    exact ⟨y,(a.trans b).mono (by omega),r⟩

end ATL.Complexity.ATSPairSAT
