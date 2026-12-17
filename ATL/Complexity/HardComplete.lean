import ATL.Complexity.HardChildren

/-! A finite serial witness for every accepting circular run. -/
namespace ATL.Complexity.HardComplete
open HardNames HardLogic HardField HardAddress HardTriple HardRules HardGraph Circular
variable {n a : Nat} (M : Machine n a) (d : Nat) (w : List Bool)
local notation "H" => horizon d
local notation "N" => names n a d
local notation "G" => graph M d w
variable (s : Fin (size d))
local notation "P" => Numbering.decode (ids d) s

theorem valid (hw : w.length ≤ H) : sat G s (rule M N d w) := by
  have b : (P).1.val < 2^d := by
    have := (P).1.isLt
    unfold horizon at this
    have := Nat.two_pow_pos d
    omega
  have z := equals_iff G s (N).time d _ 0 (time M d w s) b (Nat.two_pow_pos d)
  simp only [rule,conj,implies,neg,z]
  refine ⟨(one_iff N G s).mpr ⟨M.circularRun H w (P).1.val (P).2.1,
    fun y => (cell M d w s y).trans eq_comm⟩, ?_, ?_⟩
  · intro h
    apply (HardSeed.correct M N d w G s hw (P).2.1 (place M d w s)).mpr
    rw [cell,h]
    rfl
  · intro nz
    have pos := Nat.pos_of_ne_zero nz
    exact ⟨HardChildren.clock M d w s pos,HardChildren.moves M d w s pos,
      HardChildren.localRule M d w s pos⟩

theorem model (hw : w.length ≤ H) (h : (M.circle H w).Reports M H true) :
    CTL.FiniteSatisfiable (formula M N d w) := by
  obtain ⟨i,b,q,hc,acc⟩ := h
  rw [Machine.circle_claim_iff] at hc
  let u := (ids d).encode (Fin.last H,i,.center)
  refine ⟨size d,(G).edge,(G).label,(G).serial,u,?_⟩
  change sat G u (formula M N d w)
  rw [formula,conj,conj,accept_iff]
  refine ⟨?_,⟨b,q,acc,?_⟩,?_⟩
  · have ht := time M d w u
    unfold u at ht ⊢
    rw [Numbering.decode_encode] at ht
    simpa only [equals,all_iff,List.mem_range,literal_iff,Holds,Fin.val_last] using ht
  · rw [cell]
    unfold u
    rw [Numbering.decode_encode]
    exact hc
  · intro π _ j
    exact valid M d w (π j) hw

end ATL.Complexity.HardComplete
