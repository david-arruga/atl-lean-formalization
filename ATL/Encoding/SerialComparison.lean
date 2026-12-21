import ATL.Encoding.SerialGraph

namespace ATL.Encoding.Listed.Serial
open ATL.Encoding.Listed.Relation
variable {p : Block.Positive} {q r : Nat}


variable (X : Graph p q) (Y : Graph p r)

def step (R : Fin q → Fin r → Prop) :=
  ∀ ⦃s t⦄, R s t → ∀ u ∈ X.next s, ∃ v ∈ Y.next t, R u v

def related (back : Bool) :=
  ∃ R : Fin q → Fin r → Prop, R X.start Y.start ∧
    (∀ ⦃s t⦄, R s t → ∀ i : Fin p.val,
      (X.labels s)[i.val] = true ↔ (Y.labels t)[i.val] = true) ∧
    step X Y R ∧ (back = true → step Y X (fun t s => R s t))

theorem ordinary (R : Fin q → Fin r → Prop) :
    (model X).MatchesFor (model Y).toGame R (fun _ => True) ↔ step X Y R := by
  refine (Game.Ordinary.grand (model X).toGame (model Y).toGame R).trans ?_
  constructor
  · intro h s t a u hu
    obtain ⟨v,hv,b⟩ := h a u ((edges X s u).mpr hu)
    exact ⟨v,(edges Y t v).mp hv,b⟩
  · intro h s t a u hu
    obtain ⟨v,hv,b⟩ := h a u ((edges X s u).mp hu)
    exact ⟨v,(edges Y t v).mpr hv,b⟩

def instanceOf : Instance :=
  ⟨Wire.prefixOf (source (board X)),#v[true],(source (board Y)).states,Y.start,(board Y).rows⟩

theorem legal_pair : legal (instanceOf X Y) := ⟨valid X,valid Y⟩

theorem match_iff (R : Fin q → Fin r → Prop) :
    ((source (board X)).system (valid X)).Matches
      ((source (board Y)).system (valid Y)) R (RelationCheck.side (selected (instanceOf X Y))) ↔
    step X Y R := by
  have full : RelationCheck.side (selected (instanceOf X Y)) = (fun _ => True) := by
    funext a
    have eq : a = first := @Subsingleton.elim (Fin 1) _ _ _
    subst a
    exact propext ⟨fun _ => trivial,fun _ => rfl⟩
  apply Iff.trans (IndexedATS.matches_iff _ _ _ _)
  change (model X).MatchesFor (model Y).toGame R (RelationCheck.side (selected (instanceOf X Y))) ↔ _
  exact (congrArg ((model X).MatchesFor (model Y).toGame R) full).to_iff.trans (ordinary X Y R)

theorem reflection (b : Bool) :
    Related (instanceOf X Y) b (legal_pair X Y) ↔ related X Y b := by
  constructor
  · rintro ⟨R,h,a,f,g⟩
    exact ⟨R,h,a,(match_iff X Y R).mp f,fun t => (match_iff Y X _).mp (g t)⟩
  · rintro ⟨R,h,a,f,g⟩
    exact ⟨R,h,a,(match_iff X Y R).mpr f,fun t => (match_iff Y X _).mpr (g t)⟩

theorem comparison (b : Bool) :
    Relation.test (pair.bits (instanceOf X Y)) b = some true ↔ related X Y b :=
  (yes _ b (legal_pair X Y)).trans (reflection X Y b)

theorem one_player (b : Bool) :
    (limited 1 (pair.bits (instanceOf X Y)) b).1 = some true ↔ related X Y b := by
  have le : ∀ z, decode (pair.bits (instanceOf X Y)) = some z → z.left.players.val ≤ 1 := by
    rw [(decoded _ (instanceOf X Y)).mpr rfl]
    rintro z h
    cases h
    exact Nat.le_refl _
  rw [limited_eq _ _ _ le,erase_meter,comparison]

end ATL.Encoding.Listed.Serial
