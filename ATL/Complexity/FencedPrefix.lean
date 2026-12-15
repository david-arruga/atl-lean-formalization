import ATL.Complexity.PrefixCursor

/-! The projected input is the original word, even under the
temporary fence. The negative stack may include a partial vector. -/
namespace ATL.Complexity.FencedPrefix
open Encoding Block RegionTape ProgramIndex RowLookup AtomSite DecisionLink

def Good (x : Symbol 21) := PrefixTrack.pack (PrefixTrack.read x).1 (PrefixTrack.read x).2 = x

def dataBit : Symbol 9 → Symbol 3
  | .input b => .input b
  | _ => .blank

theorem project (w : Word) (i : Int) :
    dataBit (Machine.initialTape w i) = Machine.initialTape w i := by
  unfold Machine.initialTape
  split
  · rfl
  · split <;> rfl

theorem packed (m : Bool) (x : Symbol 9) (h : x = .blank ∨ ∃ b, x = .input b) :
    Good (BitTrack.pack m x) ∧
    (PrefixTrack.read (BitTrack.pack m x)).2 =
      dataBit x := by
  rcases h with rfl | ⟨b,rfl⟩
  · cases m <;> exact ⟨rfl,rfl⟩
  · cases m <;> cases b <;> exact ⟨rfl,rfl⟩

theorem indexed (x : GameInput) (i : Int) :
    Good (result x i) ∧ (PrefixTrack.read (result x i)).2 =
      dataBit (BitTrack.read (result x i)).2 := by
  unfold result IndexPass.output BitTrack.tape
  rw [BitTrack.unpack]
  apply packed
  unfold Machine.initialTape
  split
  · exact .inl rfl
  · split <;> simp

theorem stored {q : Nat} (st : List (RegionPass.Report q)) :
    ∀ y ∈ cells st, Good y := by
  induction st with
  | nil => simp [cells]
  | cons r rs ih =>
    intro y mem
    rw [cells,List.mem_append] at mem
    rcases mem with m | m
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      rfl
    · rcases List.mem_cons.mp m with rfl | m
      · rfl
      · exact ih y m

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)

theorem valid (good : ∀ y ∈ ys, Good y) :
    PrefixTrack.Valid (store (fixed x j) ys) := by
  intro i
  change Good (store _ _ i)
  by_cases e : i < origin ys ∨ -3 ≤ i
  · rw [store,RegionTape.outside _ _ _ _ (by unfold origin at *; omega),fixed,RegionTape.write]
    split
    · rfl
    · exact (indexed ..).1
  · exact good _ (CellSweep.through _ _ _ _ (by omega) (by unfold origin at *; omega))

theorem fits (h : Here x j a) :
    PrefixCursor.Fits (PrefixTrack.view (store (fixed x j) ys)) (encodeGame x) := by
  constructor
  · intro i l
    obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le l
    rw [PrefixTrack.view,keep _ _ _ (by omega),fixed,RegionTape.write]
    have e := (indexed x r).2
    rw [ProgramMarks.unchanged,project] at e
    split
    · rename_i eq
      have z : r = j+2 := by omega
      subst r
      rw [(tag x j a h).2] at e
      exact e
    · exact e
  · refine ⟨ys.length+3,fun i l => ?_⟩
    rw [PrefixTrack.view,store,RegionTape.outside _ _ _ _ (.inl (by unfold origin; omega)),
      fixed,RegionTape.write,if_neg (by omega),vacant _ _ (by omega)]
    rfl

def zero (x : GameInput) : Fin x.states.val := ⟨0,x.states.property⟩

theorem enter (h : Here x j a) (good : ∀ y ∈ ys, Good y) :
    let n := (encodeGame x).length
    ∃ t ≤ n+WidthCheck.limit n, Call PrefixCursor.machine 0 (store (fixed x j) ys)
      t true (first x (zero x)) (store (fixed x j) ys) := by
  let w := ((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows ++
    putTree x.formula []
  have e : encodeGame x = GameHeaders.bits x.players x.atoms x.states (putIndex x.start [] ++ w) :=
    by simp [GameHeaders.bits,encodeGame,w,index]
  have z := fits x j a ys h
  rw [e] at z ⊢
  have pos : first x (zero x) = GamePrefix.cut x.players x.atoms x.states := by
    simp [RowLookup.first,zero,LabelAddress.header,LabelAddress.earlier,GamePrefix.cut,GameHeaders.consumed,
      index,positive,putHeader_length,putIndex_length]; omega
  rw [pos]
  exact PrefixCursor.advance _ _ _ _ _ (by simp [putIndex_length]) _ (valid x j ys good) z

end ATL.Complexity.FencedPrefix
