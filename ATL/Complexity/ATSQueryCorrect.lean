import ATL.Complexity.ATSQuery

/-! The clause test is equivalent to the local certificate verifier,
including on redundant rows. Validity enters only when interpreting
this verifier as the strategic predecessor on a listed system. -/
namespace ATL.Complexity.ATSQuery
open Encoding Encoding.Guarded Encoding.Listed.Certificate ATSClauses.CNF

section
variable {k p q : Nat} (r : Listed.Row k p q)
    (c : Fin k → Bool) (u : Fin q → Bool)

def label (j : r.Profile) (v : Fin (variables r)) : Bool :=
  if h : v.val < k*q then
    let atPos := ((Numbering.fin k).prod (Numbering.fin q)).decode ⟨v.val,h⟩
    !(probe r c (values (d:=r.menus) j) atPos.2 atPos.1).out
  else (List.finRange k).any fun a => v == pick r a (j a)

theorem label_block (j : r.Profile) (a : Fin k) (t : Fin q) :
    label r c j (block r a t) = !(probe r c (values (d:=r.menus) j) t a).out := by
  let z := ((Numbering.fin k).prod (Numbering.fin q)).encode (a,t)
  have h : (block r a t).val < k*q := z.isLt
  rw [label,dif_pos h]
  simp [block]

theorem label_pick (j : r.Profile) (a : Fin k) (i : Choice r a) :
    label r c j (pick r a i) = true ↔ i = j a := by
  have h : ¬ (pick r a i).val < k*q := Nat.not_lt_of_ge (Nat.le_add_right ..)
  rw [label,dif_neg h,List.any_eq_true]
  constructor
  · rintro ⟨b,_,e⟩
    have eq := beq_iff_eq.mp e
    obtain rfl := pick_player r a b i (j b) eq
    exact (pick_eq ..).mp eq
  · rintro rfl
    exact ⟨a,List.mem_finRange _,by simp⟩

theorem label_conflict (j : r.Profile) (a : Fin k) : Conflict r c (label r c j) a := by
  intro i t hit b
  rw [label_block,Bool.not_eq_true'] at b
  have no := Bool.eq_false_iff.mp b
  rw [ne_eq,probe_spec r c j t a] at no
  have mem : c a = true := by
    apply Classical.byContradiction; intro e
    exact no ⟨fun h => False.elim (e h),i,hit⟩
  refine ⟨mem,Bool.eq_false_iff.mpr (fun f => ?_)⟩
  have e := (label_pick r c j a i).mp f
  subst i
  exact no ⟨fun _ => hit,_,hit⟩

theorem check_iff :
    Sat (formula r c u) ↔ ∃ w, (verify r c u w).out = true := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨sel,g,cov⟩ := (holds_iff r c u v).mp hv
    let j : r.Profile := fun a => Classical.choose (sel a)
    have mark (a : Fin k) : v (pick r a (j a)) = true := Classical.choose_spec (sel a)
    refine ⟨values (d:=r.menus) j,(accepted ..).mpr ⟨fun a => (j a).isLt,?_⟩⟩
    intro t h
    rw [possibleNext,every_spec] at h
    apply Classical.byContradiction; intro nope
    obtain ⟨a,ha⟩ := cov t (Bool.eq_false_iff.mpr nope)
    obtain ⟨fixes,i,hit⟩ := (probe_spec r c j t a).mp (h a)
    have mem := (g a i t hit ha).1
    have f := (g a (j a) t (fixes mem) ha).2
    exact Bool.noConfusion (f.symm.trans (mark a))
  · rintro ⟨w,e⟩
    obtain ⟨l,g⟩ := (accepted ..).mp e
    let j : r.Profile := fun a => ⟨w a,l a⟩
    refine ⟨label r c j,(holds_iff ..).mpr ⟨fun a =>
      ⟨j a,(label_pick r c j a _).mpr rfl⟩,label_conflict r c j,?_⟩⟩
    intro t ht
    apply Classical.byContradiction; intro nope
    have y : (possibleNext r c (values (d:=r.menus) j) t).out = true := by
      rw [possibleNext,every_spec]
      intro a
      apply Classical.byContradiction; intro hn
      apply nope
      exact ⟨a,by rw [label_block,Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hn⟩
    exact Bool.noConfusion (ht.symm.trans (g t y))

end

theorem correct (x : Listed.Source) (ok : x.Valid) (s : Fin x.states.val)
    (c : Fin x.players.val → Bool) (u : Fin x.states.val → Bool) :
    Sat (formula (x.rows s) c u) ↔
      (x.system ok).toModel.cpre (fun a => c a = true) (fun t => u t = true) s :=
  (check_iff _ c u).trans (Listed.Certificate.correct x ok s c u)

theorem vector (x : Listed.Source) (ok : x.Valid) (c : Vector Bool x.players.val)
    (t : Vector Bool x.states.val) (s : Fin x.states.val) :
    Sat (formula (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])) ↔
      (x.system ok).toModel.cpre (InputFormula.members c) (InputFormula.members t) s :=
  correct x ok s _ _

end ATL.Complexity.ATSQuery
