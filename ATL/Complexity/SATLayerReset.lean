import ATL.Complexity.SATLayerLoop

/-! Clear the final witness table in one excursion. The bank retains
its length and the compiled formula under every bit. -/
namespace ATL.Complexity.SATLayerReset
open Encoding SATCanvas SATTypeBits SATBankTape SATTableCounter DecisionLink TickPath

def machine : Machine 4 space where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z :=
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if digitAt z == .blank then ⟨2,z,.right⟩ else ⟨1,z,.left⟩
    else if digitAt z == .blank then ⟨3,z,.stay⟩
    else ⟨2,replace z (.input false),.right⟩

def stage (v : Word) (k : Nat) : Ink := fun i =>
  if (-4-i).toNat < k then bits v i else bits (List.replicate v.length false) i

variable (x : FormulaInput) (w v : Word)
local notation "s" => SATTypeBits.tape x w v

theorem full : stage v v.length = bits v := by
  funext i
  unfold stage
  split
  · rfl
  · rename_i h
    simp [bits,List.getElem?_eq_none (by omega : v.length ≤ (-4-i).toNat),
      List.getElem?_eq_none (by simp; omega : (List.replicate v.length false).length ≤ (-4-i).toNat)]

theorem change (k : Nat) (lt : k < v.length) :
    put (stage v (k+1)) (cell k) (.input false) = stage v k := by
  funext i
  simp only [put,stage]
  by_cases eq : i = cell k
  · subst i
    rw [if_pos rfl,show (-4-cell k).toNat = k by unfold cell; omega,if_neg (Nat.lt_irrefl _),
      SATTypeBits.get _ _ (by simp [lt]),List.getElem_replicate]
  by_cases h : i ≤ -4
  · rw [if_neg eq]
    unfold cell at eq
    split <;> split <;> first | rfl | omega
  · simp [eq,bits,h]

theorem outward (k : Nat) (le : k ≤ v.length) :
    Path machine ⟨1,cell 0,s⟩ k ⟨1,cell k,s⟩ := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have e : digitAt (s (cell k)) = .input v[k] := by
      exact (SATTypeBits.before x w v _ (by unfold cell; omega)).trans (get v k le)
    have a : Path machine ⟨1,cell k,s⟩ 1 ⟨1,cell k+(-1),s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by simp [machine,e])
    rw [show cell (k+1) = cell k+(-1) by unfold cell; omega]
    exact join (ih (by omega)) a

theorem inward (k : Nat) (le : k ≤ v.length) :
    Path machine ⟨2,cell k+1,frame x w (stage v k)⟩ k
      ⟨2,-3,SATTypeBits.tape x w (List.replicate v.length false)⟩ := by
  induction k with
  | zero =>
    rw [show stage v 0 = bits (List.replicate v.length false) by funext i; simp [stage]]
    exact .refl _
  | succ k ih =>
    have a : Path machine ⟨2,cell k,frame x w (stage v (k+1))⟩ 1
        ⟨2,cell k+1,frame x w (stage v k)⟩ := by
      rw [← change v k le]
      apply edit x w (by unfold cell; omega) rfl
      have e := SATBankTape.read x w (stage v (k+1)) (cell k) (by unfold cell; omega)
      rw [stage,show (-4-cell k).toNat = k by unfold cell; omega,if_pos (Nat.lt_succ_self _),
        SATTypeBits.get v k le] at e
      simp [machine,e]
    have z := join a (ih (by omega))
    rw [Nat.add_comm 1 k] at z
    rw [show cell (k+1)+1 = cell k by unfold cell; omega]
    exact z

theorem call :
    Call machine (-3) s (2*v.length+3) true (-3)
      (SATTypeBits.tape x w (List.replicate v.length false)) := by
  have a : Path machine ⟨0,-3,s⟩ 1 ⟨1,cell 0,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have b : Path machine ⟨1,cell v.length,s⟩ 1 ⟨2,cell v.length+1,s⟩ := by
    have e : digitAt (s (cell v.length)) = .blank :=
      (SATTypeBits.before x w v _ (by unfold cell; omega)).trans (endCell v)
    exact InputCursor.unchanged (m := .right) rfl rfl (by simp [machine,e])
  let y := SATTypeBits.tape x w (List.replicate v.length false)
  have c : Path machine ⟨2,-3,y⟩ 1 ⟨3,-3,y⟩ := by
    have e : digitAt (y (-3)) = .blank := (SATTypeBits.before x w _ (-3) (by omega)).trans rfl
    exact InputCursor.unchanged (m := .stay) rfl rfl (by simp [machine,e])
  have z := inward x w v v.length (Nat.le_refl _)
  rw [full] at z
  rw [show 2*v.length+3 = 1+v.length+(1+(v.length+1)) by omega]
  exact ⟨_,join (join a (outward x w v _ (Nat.le_refl _))) (join b (join z c)),rfl⟩

end ATL.Complexity.SATLayerReset
