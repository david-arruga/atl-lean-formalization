import ATL.Complexity.ATSClauseIndex
import ATL.Encoding.ListedCompiler

/-! MC-011. Listed rows use exactly the numbered pattern sets.
The singleton law is proved by decoding every indexed profile. -/
namespace ATL.Complexity.ATSClauses
open Encoding
variable {m n : Nat} (x : Instance m n)

def row (s : S n) : Listed.Row (players m).length 1 (states n).length where
  labels := #v[label x (decode s)]
  moves a := (actions n (name a)).map fun v => (list x (decode s) (name a) v).map encode
  positive a := by
    rw [List.length_map]
    cases name a with
    | none => change 0 < (List.finRange n).length; rw [List.length_finRange]; exact x.positive
    | some _ => exact Nat.succ_pos _

def localMove (s : S n) (a : A m) (i : Fin ((row x s).menus a).val) : Action n (name a) :=
  (actions n (name a))[i.val]'(by
    have l := i.isLt
    simp only [Listed.Row.menus,row,List.length_map] at l
    exact l)

theorem local_surjective (s : S n) (a : A m) (v : Action n (name a)) :
    ∃ i, localMove x s a i = v := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp (all_actions _ v)
  exact ⟨⟨i.val,by simp only [Listed.Row.menus,row,List.length_map]; exact i.isLt⟩,e⟩

theorem allows (s : S n) (a : A m) (i : Fin ((row x s).menus a).val) (t : S n) :
    (row x s).allows a i t ↔ (system x).allows (decode s) (name a) (localMove x s a i) (decode t) := by
  rw [← list_iff]
  unfold Listed.Row.allows
  have hi : i.val < ((row x s).moves a).length := i.isLt
  change t ∈ ((row x s).moves a)[i.val]'hi ↔ _
  simp only [row,List.getElem_map,List.mem_map]
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [decode_encode]
    exact h
  · exact fun h => ⟨decode t,h,encode_decode t⟩

def expand (s : S n) (j : (row x s).Profile) (a : Player m) : Action n a :=
  (name_player a) ▸ localMove x s (player a) (j (player a))

theorem expand_name (s : S n) (j : (row x s).Profile) (a : A m) :
    expand x s j (name a) = localMove x s a (j a) := by
  have move (b : A m) (e : b = a) (g : name b = name a) :
      (g ▸ localMove x s b (j b) : Action n (name a)) = localMove x s a (j a) := by
    subst b
    rfl
  exact move _ (player_name a) (name_player (name a))

theorem common (s : S n) (j : (row x s).Profile) (t : S n) :
    (row x s).common j t ↔ t = encode ((system x).resolve (decode s) (expand x s j)) := by
  constructor
  · intro h
    have f (a : Player m) :
        (system x).allows (decode s) a (expand x s j a) (decode t) := by
      have u := (allows x s (player a) _ t).mp (h (player a))
      rw [← expand_name,name_player] at u
      exact u
    have e := ((system x).singleton (decode s) (expand x s j) _).mp f
    exact (encode_decode t).symm.trans (congrArg encode e)
  · rintro rfl a
    rw [allows,decode_encode,← expand_name]
    exact ((system x).singleton _ _ _).mpr rfl _

theorem valid (s : S n) : (row x s).Valid :=
  fun j => ⟨_,common x s j⟩

theorem target (s : S n) (j : (row x s).Profile) :
    (row x s).target s j = encode ((system x).resolve (decode s) (expand x s j)) :=
  (common x s j _).mp (((row x s).singleton (valid x s) s j _).mpr rfl)

end ATL.Complexity.ATSClauses
