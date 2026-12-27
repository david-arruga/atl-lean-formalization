import ATL.Complexity.ATSFlagFamily

/-! Extra loop variables are actual unary inputs to the body.
The polynomial parameter remains the size of the original input. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex
variable {X J K : Type} {C : Context X} {n : X → Nat}

def idle (K : Type) : Program Bool K Bool where
  start := true
  answer := some
  instruction q _ := (q,fun _ => .stay)
  input _ := none

theorem readBank [Listing K] (C : Context X) (link : K → Option C.Port) :
    Bank C (fun x => Program.route link [] (C.data x)) := by
  refine ⟨_,_,inferInstance,inferInstance,idle K,link,some,0,fun x =>
    ⟨_,⟨0,Nat.zero_le _,rfl⟩,rfl,?_⟩⟩
  funext k
  rfl

abbrev Item (n : X → Nat) := (x : X) × Fin (n x)

def extend (h : Num C n) : Context (Item n) where
  size t := C.size t.1
  Port := Option C.Port
  data t i := match i with
    | none => unary t.2.val
    | some k => C.data t.1 k
  bound := by
    obtain ⟨e,g⟩ := C.bound
    obtain ⟨d,f⟩ := h.length
    refine ⟨max d e, fun t i => ?_⟩
    cases i with
    | none =>
      have a : n t.1 ≤ (C.size t.1+2)^d := by
        simpa only [unary,List.length_replicate] using f t.1 ()
      change (unary t.2.val).length ≤ _
      rw [unary,List.length_replicate]
      exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt t.2.isLt) a)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    | some k =>
      exact Nat.le_trans (g t.1 k) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))

theorem index (h : Num C n) : Num (extend h) (fun t => t.2.val) :=
  input (extend h) (some none)

theorem lift {b : X → Stacks J Bool} (h : Num C n) (p : Bank C b) :
    Bank (extend h) (fun t => b t.1) := by
  obtain ⟨Q,T,lq,lt,P,link,ports,d,g⟩ := p
  refine ⟨Q,T,lq,lt,P,fun i => (link i).map some,ports,d,fun t => ?_⟩
  obtain ⟨y,a,yes,hb⟩ := g t.1
  refine ⟨y,?_,yes,hb⟩
  have eq : P.enter (fun i => (link i).map some) ((extend h).data t) =
      P.enter link (C.data t.1) := by
    unfold Program.enter
    congr 1
    funext i
    simp only [Program.route]
    cases link i <;> rfl
  erw [eq]
  exact a

def masked (link : K → Option (Option J)) (i : K) : Bool :=
  match link i with
  | some none => true
  | _ => false

def wire (link : K → Option (Option J)) : Loop.Port K → Option (Unit ⊕ K)
  | .count => some (.inl ())
  | .src i => if masked link i then some (.inl ()) else some (.inr i)
  | _ => none

def original (C : Context X) (link : K → Option (Option C.Port)) (x : X) :=
  Program.route (fun i => (link i).join) [] (C.data x)

theorem bank_eq (h : Num C n) (link : K → Option (Option C.Port)) (t : Item n) :
    Program.route link [] ((extend h).data t) =
      Loop.bank (masked link) (original C link t.1) t.2.val := by
  funext i
  simp only [Loop.bank,masked,original,Program.route]
  have a (v : Option (Option C.Port)) :
      (v.map ((extend h).data t)).getD [] =
        (if masked (fun _ : Unit => v) () then unary t.2.val
          else (v.join.map (C.data t.1)).getD []) := by
    rcases v with _ | (_ | a) <;> rfl
  exact a (link i)

end ATL.Complexity.ATSRetained.Family
