import ATL.Complexity.PrefixMachine

/-! Inductive certificate for the stack machine. The subtree restores
all higher frames for arbitrary initial stack contents. -/
namespace ATL.Complexity.PrefixTrace
open ActiveMenus EndpointLeaf WordPath PrefixMachine RankStream
variable {q B : Nat} (d : Config q)

def Walk (B : Nat) (xs : List Entry) :=
  ∀ (b : Nat) (t : Stack) (s : Sink),
    (b+1)*volume xs ≤ d.row.ys.size →
    s.pos+volume xs ≤ d.row.ys.size → volume xs ≤ s.c.left → s.c.left ≤ d.row.m →
    ∃ u, Path (machine d) B ⟨.down xs.length b,t,s⟩ (cost xs)
      ⟨.up xs.length,u,scatter d.row s (ranks d.mask xs b)⟩ ∧
      ∀ j, xs.length < j → u j = t j

variable (bd : Bound d B) (x : Entry) (xs : List Entry)
def output (b : Nat) (ds : List (Fin x.radix)) :=
  ds.flatMap fun i => ranks d.mask xs (child (d.mask x.player) x.radix b i)

include bd in
theorem loop (fit : Fits d (x :: xs)) (depth : xs.length+1 ≤ d.height)
    (ih : Walk d B xs) (b : Nat) (rank : (b+1)*(x.radix*volume xs) ≤ d.row.ys.size)
    (ds : List (Fin x.radix)) (i : Nat) (t : Stack) (s : Sink)
    (ord : ∀ j (h : j < ds.length), ds[j].val = i+j) (last : i+ds.length = x.radix)
    (room : s.pos+ds.length*volume xs ≤ d.row.ys.size)
    (rem : ds.length*volume xs ≤ s.c.left) (top : s.c.left ≤ d.row.m) :
    ∃ u, Path (machine d) B ⟨.loop (xs.length+1) b i,t,s⟩ (ds.length*(cost xs+2)+1)
      ⟨.up (xs.length+1),u,scatter d.row s (output d x xs b ds)⟩ ∧
      ∀ j, xs.length+1 < j → u j = t j := by
  rw [Fits] at fit
  rw [← Nat.mul_assoc] at rank
  have cap := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive xs)) rank
  have off := bd.offset
  have rb : x.radix ≤ (b+1)*x.radix := Nat.le_mul_of_pos_left x.radix (Nat.succ_pos b)
  have bb := Nat.le_mul_of_pos_right (b+1) (show 0 < x.radix from Nat.lt_of_lt_of_le
    (by decide : 0 < 2) x.active)
  induction ds generalizing i t s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    subst i
    refine ⟨t,.step rfl ?_ ?_,fun _ _ => rfl⟩
    · simp only [machine]
      simp only [legal,fit.1]
      exact ⟨Nat.succ_pos _,depth,bd.depth,by omega,by omega,by omega,by simp⟩
    · simp only [machine,tick,fit.1,if_true,List.length_nil,Nat.zero_mul]
      exact .refl _
  | cons a ds tail =>
    have ai : a.val = i := ord 0 (by simp)
    subst i
    simp only [List.length_cons,Nat.succ_mul] at room rem last
    have ch := RankPeak.childBound x b a (d.mask x.player)
    let w := child (d.mask x.player) x.radix b a
    let r := scatter d.row s (ranks d.mask xs w)
    obtain ⟨u,p,frame⟩ := ih w (save t (xs.length+1) b a.val) s
      (Nat.le_trans (Nat.mul_le_mul_right _ ch.2.1) rank) (by omega) (by omega) top
    have restored : u (xs.length+1) = (b,a.val) := by
      rw [frame _ (by omega),save,if_pos rfl]
    have cnt := counts d.row s (ranks d.mask xs w)
    rw [EndpointLeaf.length] at cnt
    obtain ⟨v,z,keep⟩ := tail (a.val+1) u r
      (by intro j h; have := ord (j+1) (by simp [h]); rw [List.getElem_cons_succ] at this; omega)
      (by omega) (by unfold r; omega) (by unfold r; omega) (by unfold r; omega)
    refine ⟨v,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,show ds.length*(cost xs+2)+(cost xs+2)+1 =
          cost xs+(ds.length*(cost xs+2)+1+1)+1 by omega]
      refine .step rfl ?_ ?_
      · simp only [machine]
        simp only [legal,fit.1]
        exact ⟨Nat.succ_pos _,depth,bd.depth,by omega,by omega,by omega,
          fun _ => ⟨fit.2.1,bd.players,by omega⟩⟩
      · simp only [machine]
        rw [tick,fit.1,if_neg (Nat.ne_of_lt a.isLt),output,List.flatMap_cons,EndpointLeaf.append]
        refine join p (.step rfl ?_ ?_)
        · dsimp only
          rw [legal,restored]
          exact ⟨by omega,bd.depth,fun _ => ⟨by dsimp; omega,by dsimp; omega⟩⟩
        · dsimp only
          rw [tick,if_neg (by omega),restored]
          exact z
    · intro j h
      rw [keep j h,frame j (by omega),save,if_neg (by omega)]

include bd in
theorem walk (l : List Entry) (fit : Fits d l) (depth : l.length ≤ d.height) :
    Walk d B l := by
  have off := bd.offset
  have banks := bd.banks
  induction l with
  | nil =>
    intro b t s rank room rem top
    change (b+1)*1 ≤ _ at rank
    change s.pos+1 ≤ _ at room
    change 1 ≤ _ at rem
    refine ⟨t,.step rfl ?_ (.refl _),fun _ _ => rfl⟩
    exact ⟨by omega,by omega,bd.states,by omega,by omega,rem,top,by omega⟩
  | cons y ys ih =>
    intro b t s rank room rem top
    rw [List.length_cons] at depth
    have := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive _)) rank
    rw [Fits] at fit
    obtain ⟨u,h,f⟩ := loop d bd y ys fit depth (ih fit.2.2 (by omega)) b rank
      (List.finRange y.radix) 0 t s (by simp) (by simp)
      (by rw [List.length_finRange]; exact room) (by rw [List.length_finRange]; exact rem) top
    rw [List.length_finRange] at h
    exact ⟨u,.step rfl ⟨Nat.le_trans depth bd.depth,by omega⟩ h,f⟩

end ATL.Complexity.PrefixTrace
