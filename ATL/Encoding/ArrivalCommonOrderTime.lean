import ATL.Encoding.ArrivalCommonPermute

namespace ATL.Encoding.Listed.Forward.Common.Order
open Scanner
variable (x : GameInput) (s : Forward.State x)
local notation "R" => Forward.row x s

theorem delayed (f g : Player x → Player x) (hf : Reorders f) (hg : Reorders g)
    (as bs cs : List (Player x)) (a b : Player x)
    (late : sequenceOf f = as ++ a::bs) (early : sequenceOf g = b::cs)
    (h : ∀ i ∈ as, x.game.moveCount s i ≠ 1)
    (one : x.game.moveCount s a = 1) (other : x.game.moveCount s b = 1) :
    let l := permute R f
    let e := permute R g
    (ordinary l).length = (ordinary e).length ∧
    (Scanner.compact l).length = (Scanner.compact e).length ∧
    rowTime l = rowTime e + (as.map (visitCharge x s)).sum := by
  intro l e
  have st := stable R f hf
  have se := stable R g hg
  have u := first_slot x s as bs a h one
  have v := first_slot x s [] cs b (by simp) other
  simp only [List.nil_append,List.map_nil,List.sum_nil,Nat.zero_add] at v
  unfold sequenceOf at late early
  have eq : (Scanner.compact l).length = (Scanner.compact e).length := by
    unfold l e
    simp only [Scanner.compact,front,List.length_append,selected,late,early,u.2,v.2,
      st.2.1,se.2.1]
    rfl
  refine ⟨st.1.trans se.1.symm,eq,?_⟩
  rw [rowTime,rowTime,eq]
  unfold l e
  rw [st.2.2,se.2.2,searchTime,searchTime,seek,seek,late,early,u.1,v.1]
  omega

theorem first_available (is : List (Player x))
    (available : ∃ a ∈ is, x.game.moveCount s a = 1) :
    ∃ as a bs, is = as ++ a::bs ∧ (∀ i ∈ as, x.game.moveCount s i ≠ 1) ∧
      x.game.moveCount s a = 1 := by
  induction is with
  | nil => simp at available
  | cons i is ih =>
    by_cases h : x.game.moveCount s i = 1
    · exact ⟨[],i,is,rfl,by simp,h⟩
    obtain ⟨j,hj,hj'⟩ := available
    have m := (List.mem_cons.mp hj).resolve_left (fun e => h (e ▸ hj'))
    obtain ⟨as,a,bs,rfl,all,one⟩ := ih ⟨_,m,hj'⟩
    exact ⟨i::as,a,bs,rfl,by simpa using And.intro h all,one⟩

theorem best (g : Player x → Player x) (hg : Reorders g)
    (cs : List (Player x)) (b : Player x)
    (early : sequenceOf g = b::cs) (one : x.game.moveCount s b = 1)
    (f : Player x → Player x) (hf : Reorders f) :
    rowTime (permute R g) ≤ rowTime (permute R f) := by
  have m : b ∈ sequenceOf f := (List.Perm.mem_iff hf).mpr (List.mem_finRange _)
  obtain ⟨as,a,bs,late,h,ha⟩ := first_available x s _ ⟨b,m,one⟩
  rw [(delayed x s f g hf hg as bs cs a b late early h ha one).2.2]
  exact Nat.le_add_right _ _

end ATL.Encoding.Listed.Forward.Common.Order
