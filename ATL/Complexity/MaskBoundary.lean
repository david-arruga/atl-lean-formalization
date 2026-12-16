import ATL.Complexity.InstructionQuery

/-! A strategic opcode determines a mark-free interval. The next
instruction mark or the end of the word identifies its right endpoint. -/
namespace ATL.Complexity.MaskBoundary
open Encoding Instructions OpPositions DecisionLink CounterCriterion

theorem interval {k p : Nat} (ops : List (Op k p)) (u : Word) (i : Nat)
    (o : Op k p) (h : i ∈ starts u.length ops) (w : Word)
    (e : (u ++ bits ops).drop i = put o w) :
    let j := i+(put o []).length
    (∀ n ∈ starts u.length ops, i < n → j ≤ n) ∧
      (j ∈ starts u.length ops ∨ j = (u ++ bits ops).length) := by
  induction ops generalizing u with
  | nil => simp [starts] at h
  | cons a os ih =>
    rw [starts] at h ⊢
    rw [show bits (a :: os) = put a (bits os) from rfl] at e ⊢
    rcases List.mem_cons.mp h with eq | mem
    · subst i
      rw [List.drop_left] at e
      have g := congrArg (Instructions.read k p) e
      rw [read_put,read_put] at g
      have eq := (Option.some.inj g)
      have t := congrArg Prod.fst eq
      change a = o at t
      subst a
      constructor
      · intro n hn l
        exact ((ordered _ os).2 n ((List.mem_cons.mp hn).resolve_left (by omega))).1
      · cases os with
        | nil => right; simp [bits]
        | cons b bs => left; simp [starts]
    · rw [OpPositions.append a (bits os),← List.append_assoc] at e ⊢
      have l := ((ordered _ os).2 i mem).1
      have g := ih (u ++ put a []) (by rw [List.length_append]; exact mem) e
      rw [List.length_append (as := u)] at g
      refine ⟨?_,g.2.imp_left (List.mem_cons_of_mem _)⟩
      intro n hn lt
      exact g.1 n ((List.mem_cons.mp hn).resolve_left (by omega)) lt

variable (x : GameInput) (i : Nat) (c : Vector Bool x.players.val)
  (st : List (RegionPass.Report x.states.val))
local notation "K" => x.players.val
local notation "W" => encodeGame x

def Strategic := Site x i (.next c) ∨ Site x i (.always c) ∨ Site x i (.until c)

theorem gap (h : Strategic x i c) :
    (∀ n ∈ ProgramIndex.startsAt x, i < n → i+3+K ≤ n) ∧
      (i+3+K ∈ ProgramIndex.startsAt x ∨ i+3+K = (W).length) := by
  have e : W = ProgramIndex.data x ++ bits (code x.formula) := by
    rw [ProgramIndex.split,bits,same_bits]; rfl
  rcases h with ⟨m,w,t⟩ | ⟨m,w,t⟩ | ⟨m,w,t⟩
  all_goals
    rw [e] at t ⊢
    have g := interval (code x.formula) (ProgramIndex.data x) i _ m w t
    simp only [put,List.length_cons,List.append_nil,Vector.length_toList] at g
    simpa only [ProgramIndex.startsAt,show i+(K+1+1+1) = i+3+K by omega] using g

def edge (z : Symbol 45) :=
  let v := BitTrack.read (RowTrack.read z).2
  v.1 || v.2 == .blank

theorem detected (n : Nat) :
    edge (IndexedAtom.layoutAt x st n) = true ↔
      n ∈ ProgramIndex.startsAt x ∨ (W).length ≤ n := by
  simp only [edge,IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack,RegionTape.layout,
    RegionTape.keep _ _ _ (by omega : -3 ≤ (n : Int)),ProgramMarks.unchanged,
    Bool.or_eq_true,ProgramMarks.marked_iff,Machine.initialTape,Int.toNat_natCast,
    if_neg (by omega : ¬ (n : Int) < 0)]
  by_cases lt : n < (W).length
  · rw [List.getElem?_eq_getElem lt]
    simp [Nat.not_le.mpr lt]
    exact ⟨fun ⟨j,m,e⟩ => (show n = j by omega).symm ▸ m,fun m => ⟨n,m,rfl⟩⟩
  rw [List.getElem?_eq_none (by omega)]
  simp [Nat.le_of_not_lt lt]

end ATL.Complexity.MaskBoundary
