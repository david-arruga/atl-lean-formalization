import ATL.Complexity.StackNeg

/-! A temporary symbol distinct from both versions of each data bit.
The selected instruction branch remembers the first bit for restoration. -/
namespace ATL.Complexity.ReturnMark
open Encoding RegionTape StackTravel ProgramIndex DecisionLink BitTrack

def flag : Cell := .work 0
def park (x : GameInput) (j : Nat) := write (result x) j flag

theorem clearPark (x : GameInput) (j : Nat) : StackTravel.clear (park x j) := by
  intro i h
  rw [park,RegionTape.write,if_neg (by omega)]
  exact indexed x i h

theorem valid (x : GameInput) (i : Int) (l : -3 < i) (u : i < (encodeGame x).length) :
    ∃ m b, result x i = pack m (.input b) := by
  unfold result IndexPass.output BitTrack.tape
  have pos : 0 ≤ i+2 := by omega
  have len : (AuxHeader.aux ++ (data x ++ putTree x.formula [])).length =
      2+(encodeGame x).length := by rw [ProgramIndex.split,List.length_append]; rfl
  rw [Machine.initialTape,if_neg (by omega),List.getElem?_eq_getElem (by omega)]
  exact ⟨_,_,rfl⟩

theorem safe (x : GameInput) (i : Int) (l : -3 < i) (u : i < (encodeGame x).length) :
    result x i ≠ .blank ∧ result x i ≠ flag := by
  obtain ⟨m,b,h⟩ := valid x i l u
  rw [h]
  cases m <;> cases b <;> decide

theorem marked (x : GameInput) (j : Nat) (h : j ∈ startsAt x) :
    ∃ b, result x j = pack true (.input b) := by
  have lt := (RemainingMarks.initial x).below j (List.mem_reverse.mpr h)
  obtain ⟨m,b,e⟩ := valid x j (by omega) (by omega)
  have eq := (ProgramMarks.marked_iff x j).2 ⟨j,h,rfl⟩
  rw [e,unpack] at eq
  exact ⟨b,by rw [e]; exact congrArg (fun z => pack z (.input b)) eq⟩

theorem commute (s : Tape 21) (xs : Strip) (j : Nat) (y : Cell) :
    write (store s xs) j y = store (write s j y) xs := by
  have go : ∀ (zs : Strip) (i : Int), i+zs.length ≤ (j : Int) →
      write (place s i zs) j y = place (write s j y) i zs := by
    intro zs
    induction zs with
    | nil => intros; rfl
    | cons z zs ih =>
      intro i l
      rw [List.length_cons] at l
      simp only [place]
      rw [← ih _ (by omega)]
      funext k
      simp only [RegionTape.write]
      split <;> split <;> first | rfl | omega
  exact go xs _ (by unfold origin; omega)

theorem restore (x : GameInput) (j : Nat) (xs : Strip) :
    write (store (park x j) xs) j (result x j) = store (result x) xs := by
  rw [commute]
  have e : write (park x j) j (result x j) = result x := by
    funext k; by_cases h : k = (j : Int) <;> simp [park,RegionTape.write,h]
  rw [e]

end ATL.Complexity.ReturnMark
