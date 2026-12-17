import ATL.Complexity.SATPrior

/-! Address order suffices for first occurrence because different
variants at a single site never emit equal words. -/
namespace ATL.Complexity.SATStable
open Encoding SATVirtual SATPrior SATVisit SATRetain SATIndex

variable (x : FormulaInput)

theorem addresses_eq : addresses x = (positions x).filter (selected x) := by
  rw [addresses,SATRepresentatives.selected,SATRepresentatives.restore,SATReadback.marks]
  rfl

theorem member_iff (e : Entry) : e ∈ entries x ↔ e.addr ∈ positions x ∧
    selected x e.addr = true ∧ e.kind ∈ kinds (source x e.addr) := by
  cases e
  simp [SATVirtual.entries,addresses_eq,groupAt,and_assoc]
  grind

theorem fresh_iff (e : Entry) : fresh x e = true ↔
    ∀ a ∈ entries x, a.addr < e.addr → key x a ≠ key x e := by
  simp only [fresh,SATFresh.prior,List.all_eq_true,List.mem_filter,List.mem_reverse,
    decide_eq_true_eq,different,Bool.or_eq_true,Bool.not_eq_true',SATGroupTest.different_iff,
    groupAt,List.map_map,List.mem_map,Function.comp_apply,member_iff]
  constructor
  · intro h a ha lt eq
    rcases h a.addr ⟨ha.1,lt⟩ with bad | no
    · simp [ha.2.1] at bad
    exact no ⟨a.kind,ha.2.2,eq⟩
  · intro h j hj
    cases b : selected x j with
    | false => exact .inl rfl
    | true =>
      right
      rintro ⟨k,hk,eq⟩
      exact h ⟨j,k⟩ ⟨hj.1,b,hk⟩ hj.2 eq

def ordered (a b : Entry) := key x a = key x b → a.addr < b.addr

private theorem unequal (w : Word) (k : Nat) :
    w ≠ notTag ++ w ∧ w ≠ nextTag ++ (mask k w ++ w) ∧
    w ≠ notTag ++ (nextTag ++ (mask k w ++ w)) ∧
    notTag ++ w ≠ notTag ++ (nextTag ++ (mask k w ++ w)) ∧
    nextTag ++ (mask k w ++ w) ≠ notTag ++ (nextTag ++ (mask k w ++ w)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> have len := congrArg List.length h <;>
    simp [notTag,nextTag] at len <;> omega

theorem order : (entries x).Pairwise (ordered x) := by
  rw [SATVirtual.entries,List.pairwise_flatMap]
  constructor
  · intro i _
    obtain ⟨a,b,c,d,e⟩ := unequal (source x i) x.players
    have ne : notTag ++ source x i ≠ nextTag ++ (mask x.players (source x i) ++ source x i) := by
      simp [notTag,nextTag]
    unfold groupAt kinds
    split <;> simp [ordered,key,render] <;> grind
  · rw [addresses_eq]
    have ord : (positions x).Pairwise (· < ·) := (OpPositions.ordered ..).1
    apply (ord.filter (selected x)).imp
    intro i j lt a ha b hb _
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact lt

theorem filter_eq (xs : List Entry) (f : Entry → Bool) (ord : xs.Pairwise (ordered x))
    (ok : ∀ a ∈ xs, f a = true ↔ ∀ b ∈ xs, b.addr < a.addr → key x b ≠ key x a) :
    xs.filter f = retain x xs := by
  match xs with
  | [] => rw [retain]; rfl
  | a :: xs =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have yes := (ok a (by simp)).mpr (by
      intro b hb lt eq
      rcases List.mem_cons.mp hb with rfl | m
      · omega
      have := head b m eq.symm
      omega)
    let p := fun b => !(key x b == key x a)
    have sub : xs.filter f = (xs.filter p).filter f := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro b hb
      by_cases good : f b = true
      · have ne : key x b ≠ key x a := fun e =>
          (ok b (by simp [hb])).mp good a (by simp) (head b hb e.symm) e.symm
        simp [p,ne]
      · simp [good]
    rw [List.filter_cons,if_pos yes,retain,sub]
    congr 1
    apply filter_eq _ f (tail.filter p)
    intro b hb
    obtain ⟨m,ne⟩ := List.mem_filter.mp hb
    have d : key x b ≠ key x a := by simpa [p] using ne
    rw [ok b (by simp [m])]
    constructor
    · exact fun h c hc => h c (List.mem_cons_of_mem _ (List.mem_filter.mp hc).1)
    intro h c hc lt eq
    rcases List.mem_cons.mp hc with rfl | mc
    · exact d eq.symm
    exact h c (List.mem_filter.mpr ⟨mc,by simp [p,eq,d]⟩) lt eq
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem retained : (entries x).filter (fresh x) = representatives x :=
  filter_eq x _ _ (order x) (fun e _ => fresh_iff x e)

end ATL.Complexity.SATStable
