import ATL.Satisfiability.HintikkaClosure

/-! A label restriction retaining the H6 and H7 witnesses, without
changing the frame or requiring total labels. -/
namespace ATL.Hintikka
open Form
variable {A P S : Type}

def size : Form A P → Nat
  | atom _ => 1
  | neg f | next _ f | always _ f => 1 + size f
  | imp f g | «until» _ f g => 1 + size f + size g

theorem kit_size (f : Form A P) : (kit f).length ≤ 11 * size f := by
  induction f <;> simp only [kit,pair,stepPool,joinPool,size,List.length_append,
    List.length_cons,List.length_nil] <;> omega

theorem source_size (f : Formula A P) : size (source f) ≤ 2 * f.nodeCount := by
  induction f <;> simp only [source,size,Formula.nodeCount] <;> omega

theorem core_bound (f : Formula A P) : (kit (source f)).length ≤ 22 * f.nodeCount := by
  have := kit_size (source f)
  have := source_size f
  omega

variable {D E : Form A P → Prop}

theorem restrict_closed (d : Closed D) (e : Enough E) : Closed (fun f => D f ∧ E f) where
  double f h := ⟨d.double f h.1,e _ h.2 f (by simp [needs,negative])⟩
  refute f g h := by
    obtain ⟨a,b⟩ := d.refute _ _ h.1
    exact ⟨⟨a,e _ h.2 _ (by simp [needs,negative])⟩,b,e _ h.2 _ (by simp [needs,negative])⟩
  grand f h := ⟨d.grand f h.1,e _ h.2 _ (by simp [needs,negative,dual])⟩
  persist C f h := by
    obtain ⟨a,b⟩ := d.persist _ _ h.1
    exact ⟨⟨a,e _ h.2 _ (by simp [needs])⟩,b,e _ h.2 _ (by simp [needs])⟩
  imply f g h := (d.imply _ _ h.1).imp
    (fun a => ⟨a,e _ h.2 _ (by simp [needs])⟩) (fun b => ⟨b,e _ h.2 _ (by simp [needs])⟩)
  progress C f g h := (d.progress _ _ _ h.1).imp
    (fun a => ⟨a,e _ h.2 _ (by simp [needs])⟩) (fun b => ⟨b,e _ h.2 _ (by simp [needs])⟩)
  block C f g h := (d.block _ _ _ h.1).imp
    (fun a => ⟨a,e _ h.2 _ (by simp [needs,negative])⟩)
    (fun b => ⟨b,e _ h.2 _ (by simp [needs,negative])⟩)
  fail C f h := (d.fail _ _ h.1).imp
    (fun a => ⟨a,e _ h.2 _ (by simp [needs,negative])⟩)
    (fun b => ⟨b,e _ h.2 _ (by simp [needs,negative])⟩)

def cut (L : Labels A S P) (D : Form A P → Prop) : Labels A S P :=
  fun s f => L s f ∧ D f

theorem restrict {G : Game A S} {L : Labels A S P} (h : Structure G L) (e : Enough E) :
    Structure G (cut L E) where
  consistent s f n a := h.consistent _ _ n.1 a.1
  closed s := restrict_closed (h.closed s) e
  next s C f a := G.cpre_mono C (fun _ b => ⟨b,e _ a.2 f (by simp [needs])⟩) (h.next _ _ _ a.1)
  counter s C f a := by
    obtain ⟨c,r⟩ := h.counter _ _ _ a.1
    exact ⟨c,fun m => ⟨r m,e _ a.2 _ (by simp [needs,negative])⟩⟩
  fulfil s C f g a := by
    obtain ⟨F,u⟩ := h.fulfil _ _ _ _ a.1
    refine ⟨F,fun v q => ?_⟩
    obtain ⟨i,hit,before⟩ := u v q
    exact ⟨i,⟨hit,e _ a.2 _ (by simp [needs])⟩,fun j l => ⟨before j l,e _ a.2 _ (by simp [needs])⟩⟩
  failure s C f a := by
    obtain ⟨R,u⟩ := h.failure _ _ _ a.1
    refine ⟨R,fun v q => ?_⟩
    obtain ⟨i,miss⟩ := u v q
    exact ⟨i,miss,e _ a.2 _ (by simp [needs,negative])⟩

theorem finite_labels (G : Game A S) (f : Formula A P) (s : S) :
    (∃ V : S → P → Prop, (Model.mk G V).Satisfies f s) ↔
      ∃ L : Labels A S P, Structure G L ∧ L s (source f) ∧
        ∀ t g, L t g → g ∈ kit (source f) := by
  rw [on_frame]
  constructor
  · rintro ⟨L,h,a⟩
    exact ⟨_,restrict h (sufficient (source f)),⟨a,(signs _).1⟩,fun _ _ g => g.2⟩
  · rintro ⟨L,h,a,_⟩
    exact ⟨L,h,a⟩

end ATL.Hintikka
