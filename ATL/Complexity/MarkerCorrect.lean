import ATL.Complexity.FlatHardness
import ATL.Complexity.MarkerNumber

/-! Pointed finite serial equisatisfiability, using exactly q+p+2 vertices in the forward construction. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

theorem expand {f : F p} (h : Small f) (a : CTL.FiniteSatisfiable f) :
    CTL.FiniteSatisfiable (reduce f) := by
  obtain ⟨q,e,l,s,u,b⟩ := a
  let G : Graph (Fin q) p := ⟨e,l,s⟩
  let c := (Numbering.fin q).sum (Numbering.fin (p+2))
  let D := number c (tagged G)
  refine ⟨_,D.edge,D.label,D.serial,c.encode (.inl u),
    (number_iff c _ _ (small f) (G:=tagged G)).mpr ?_⟩
  rw [reduce,conj,conj,ag_iff]
  exact ⟨realLeft G u,fun v _ => invariant G v,
    (transfer (link G) f h (s:=u) (t:=.inl u) rfl).mp b⟩

theorem correct (f : F p) (h : Small f) :
    CTL.FiniteSatisfiable (reduce f) ↔ CTL.FiniteSatisfiable f :=
  ⟨reflect h,expand h⟩

def one (w : Word) :=
  ∃ f : F 1, Small f ∧ w = SerialHardness.code f ∧ CTL.FiniteSatisfiable f

theorem onCode (f : F p) (h : Small f) :
    one (SerialHardness.code (reduce f)) ↔ CTL.FiniteSatisfiable f := by
  rw [← correct f h]
  refine ⟨?_,fun a => ⟨_,small f,rfl,a⟩⟩
  rintro ⟨g,b,e,t⟩
  exact (SerialHardness.canonical _ (small f)).mp ⟨_,g,b,e,t⟩

def out : SerialMaps.Output := fun {_} f => SerialHardness.code (reduce f)

theorem word (w : Word) : one (SerialMaps.translate out w) ↔ SerialHardness.language w := by
  by_cases a : Serial.Good w
  · obtain ⟨p,f,h,rfl⟩ := Serial.good_iff.mp a
    rw [SerialMaps.canonical_map out f h,SerialHardness.canonical f h]
    exact onCode f h
  · rw [Serial.invalid out a]
    exact iff_of_false (fun ⟨g,_,e,_⟩ => FlatSAT.nonempty _ e.symm)
      (fun ⟨_,f,h,b,_⟩ => a (Serial.good_iff.mpr ⟨_,f,h,b⟩))

end ATL.Complexity.Marker
