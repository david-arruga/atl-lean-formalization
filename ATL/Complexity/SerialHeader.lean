import ATL.Complexity.SerialScan

/-! The first three bits must be 101. This both forces one player and
pays for the first atom. The remaining unary count is the largest legal
index. A truncated header leaves the machine on the rejection path. -/
namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def init := Prog.atom fun _ _ => {write := {home := true,top := some false}}
def tally := Prog.loop (.branch (.atom fun i c =>
  {write := c,flag := i.getD false,take := i.getD false}) (inc true) stop)
def parse := seq tally (bit scan stop)
def leader := bit stop (bit (bit stop parse) stop)
def validator := seq init leader

variable {w r x : Word} {B : Nat}

theorem init_run : Run w B init (initial w) (base w [false] []) true [] := by
  have g := Run.atom (s := initial w) (w := w) (B := B)
    (r := fun _ _ => {write := {home := true,top := some false}}) rfl (Nat.zero_le _)
  have e : put (fun _ => blank) 0 {home := true,top := some false} = bank true [false] [] := by
    funext j
    cases j <;> simp [bank,put,blank,atHome]
  simpa [init,advance,initial,Transducer.move,e,base] using g

theorem tally_run (sz : x.length = indexWidth (value x+1)) (room : x.length ≤ B)
    (bound : value x + r.length < 2^B) :
    ∃ z t, Run w B tally (base r x []) (base t z []) false [] ∧
      z.length = indexWidth (value z + 1) ∧ z.length ≤ B ∧
      value z + t.length < 2^B ∧
      match readHeader r with
      | none => t = []
      | some (n,u) => t = false :: u ∧ value z = value x + n := by
  induction r generalizing x with
  | nil => exact ⟨x,[],.done (no (plain (Nat.zero_le _) rfl) (skip (Nat.zero_le _) false)),
      sz,room,bound,rfl⟩
  | cons b r ih =>
    cases b
    · exact ⟨x,false :: r,.done (no (plain (Nat.zero_le _) rfl) (skip (Nat.zero_le _) false)),
        sz,room,bound,rfl,rfl⟩
    · simp only [List.length_cons] at bound
      obtain ⟨z,t,g,a,c,d,e⟩ := ih (bump_exact x sz) (bump_width x room (by omega))
        (by rw [bump_value]; omega)
      have k := Run.atom (s := base (true :: r) x []) (w := w) (B := B)
        (r := fun i c => {write := c,flag := i.getD false,take := i.getD false}) rfl (Nat.zero_le _)
      have l : Run w B (.atom fun i c => {write := c,flag := i.getD false,take := i.getD false})
          (base (true :: r) x []) (base r x []) true [] := by
        simpa [base,advance,Transducer.move] using k
      refine ⟨z,t,.more (yes l (inc_run true x [] room)) g,a,c,d,?_⟩
      rw [readHeader]
      cases q : readHeader r with
      | none => rw [q] at e; exact e
      | some u =>
        obtain ⟨n,u⟩ := u
        rw [q] at e
        simp only [Option.map_some]
        exact ⟨e.1,by rw [e.2,bump_value]; omega⟩

def Good (w : Word) : Prop :=
  ∃ (n : Nat) (t : Word), w = true :: false :: true :: putHeader n t ∧ Forest (n+1) 1 t

def Ready (w : Word) (B : Nat) (q : Prog) (r : Word) : Prop :=
  ∃ t x y b, Run w B q (base r [false] []) (base t x y) b [] ∧
    (b = true ↔ Good w) ∧ (b = true → ∃ n u,
      w = true :: false :: true :: putHeader n u ∧ Forest (n+1) 1 u ∧
      x.length = indexWidth (n+1) ∧ x.length ≤ B)

theorem parse_run (h : w = true :: false :: true :: r) (pos : 0 < B)
    (bound : w.length < 2^B) : Ready w B parse r := by
  have small : value [false] + r.length < 2^B := by
    simp [h,value] at *; omega
  obtain ⟨z,t,g,a,c,d,e⟩ := tally_run (w := w) (by rfl) pos small
  have eq : Good w ↔ ∃ n u, readHeader r = some (n,u) ∧ Forest (n+1) 1 u := by
    simp only [Good,h,readHeader_iff,List.cons.injEq,true_and]
  cases q : readHeader r with
  | none =>
    rw [q] at e
    change t = [] at e
    subst t
    refine ⟨_,_,_,_,thenRun g (bit_nil scan stop),?_,by simp⟩
    simp [eq,q]
  | some pair =>
    obtain ⟨n,u⟩ := pair
    rw [q] at e
    obtain ⟨rfl,v⟩ := e
    simp [value] at v
    rw [v] at a
    obtain ⟨t,y,b,k,f⟩ := validate (w := w) (r := u) (y := []) a
      (by rw [v]) c (Nat.zero_le _) (by simp [value]; simp at d; omega)
    simp only [value,Nat.zero_add] at f
    refine ⟨t,z,y,b,thenRun g (bit_cons (a := false) k),?_,?_⟩
    · simp [eq,q,f]; grind
    · exact fun hb => ⟨n,u,by rw [h,(readHeader_iff ..).mp q],f.mp hb,a,c⟩

theorem lead_run (pos : 0 < B) (bound : w.length < 2^B) : Ready w B leader w := by
  by_cases pre : ∃ r, w = true :: false :: true :: r
  · obtain ⟨r,h⟩ := pre
    obtain ⟨t,x,y,b,g,f,e⟩ := parse_run h pos bound
    subst w
    exact ⟨t,x,y,b,bit_cons (a := true) (bit_cons (a := false) (bit_cons (a := true) g)),f,e⟩
  have bad : ¬ Good w := fun ⟨_,_,a,_⟩ => pre ⟨_,a⟩
  suffices ∃ t, Run w B leader (base w [false] []) (base t [false] []) false [] by
    obtain ⟨t,g⟩ := this
    exact ⟨_,_,_,_,g,iff_of_false (by decide) bad,by simp⟩
  unfold leader
  cases w with
  | nil => exact ⟨_,bit_nil ..⟩
  | cons a r =>
    cases a
    · exact ⟨_,bit_cons (skip (Nat.zero_le _) false)⟩
    cases r with
    | nil => exact ⟨_,bit_cons (bit_nil ..)⟩
    | cons b r =>
      cases b
      · cases r with
        | nil => exact ⟨_,bit_cons (bit_cons (bit_nil ..))⟩
        | cons d r =>
          cases d
          · exact ⟨_,bit_cons (bit_cons (bit_cons (skip (Nat.zero_le _) false)))⟩
          · exact (pre ⟨_,rfl⟩).elim
      · exact ⟨_,bit_cons (bit_cons (skip (Nat.zero_le _) false))⟩

theorem validate_word (pos : 0 < B) (bound : w.length < 2^B) :
    ∃ t x y b, Run w B validator (initial w) (base t x y) b [] ∧
      (b = true ↔ Good w) ∧ (b = true → ∃ n u,
        w = true :: false :: true :: putHeader n u ∧ Forest (n+1) 1 u ∧
        x.length = indexWidth (n+1) ∧ x.length ≤ B) := by
  obtain ⟨_,_,_,_,g,f,e⟩ := lead_run pos bound
  exact ⟨_,_,_,_,thenRun init_run g,f,e⟩

theorem good_iff : Good w ↔ ∃ p, ∃ f : HardLogic.F p,
    HardFragment.Small f ∧ w = SerialHardness.code f := by
  constructor
  · rintro ⟨n,u,h,g⟩
    obtain ⟨t,a,rfl⟩ := tree_iff.mp g
    refine ⟨_,SerialMaps.candidate t,SerialMaps.small t,?_⟩
    exact h.trans ((SerialMaps.guard t).mpr a)
  · rintro ⟨p,f,ok,rfl⟩
    have pos := FormulaInput.atoms_pos ⟨1,p,f.toInput⟩
    change 0 < p at pos
    cases p with
    | zero => contradiction
    | succ p =>
      refine ⟨p,putTree f.toInput [],rfl,.cons f.toInput ?_ .nil⟩
      rw [← SerialMaps.local_iff,SerialMaps.recover f ok]

theorem invalid (out : SerialMaps.Output) (h : ¬ Good w) :
    SerialMaps.translate out w = [] := by
  unfold SerialMaps.translate
  cases decodeFormula w with
  | none => rfl
  | some x =>
    apply if_neg
    exact fun e => h (good_iff.mpr ⟨_,_,SerialMaps.small x.tree,e⟩)

end ATL.Complexity.Serial
