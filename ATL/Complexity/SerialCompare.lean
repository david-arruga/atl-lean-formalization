import ATL.Complexity.SerialField
import ATL.Complexity.PaddedIndex
import ATL.Complexity.PreservingAdd

namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def valid (x r : Word) : Prop :=
  x.length ≤ r.length ∧ value (r.take x.length).reverse ≤ value x

instance (x r : Word) : Decidable (valid x r) := by unfold valid; infer_instance

theorem snoc (x : Word) (b : Bool) :
    value (x ++ [b]) = value x + 2^x.length * b.toNat := by
  induction x with
  | nil => simp [value]
  | cons a t ih =>
    simp only [List.cons_append,List.length_cons,value,ih,Nat.pow_succ,Nat.mul_assoc]
    rw [← Nat.mul_assoc _ 2, Nat.mul_comm _ 2, Nat.mul_assoc 2]
    omega

theorem valid_cons (x r : Word) (b a : Bool) :
    valid (x ++ [b]) (a :: r) ↔ x.length ≤ r.length ∧
      (a = false ∧ b = true ∨ a = b ∧ valid x r) := by
  unfold valid
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    List.take_succ_cons,List.reverse_cons,snoc]
  have fit := fits x
  by_cases le : x.length ≤ r.length
  · have g := fits (r.take x.length).reverse
    rw [List.length_reverse,List.length_take,Nat.min_eq_left le] at *
    cases a <;> cases b <;> simp <;> omega
  · simp [le]

theorem valid_index {p : Nat} {x : Word} (sz : x.length = indexWidth p) (e : value x + 1 = p)
    (r : Word) : valid x r ↔ ∃ (i : Fin p) (t : Word), r = putIndex i t := by
  constructor
  · rintro ⟨len,le⟩
    let i : Fin p := ⟨value (r.take x.length).reverse,by omega⟩
    have eq : (putIndex i []).reverse = (r.take x.length).reverse := by
      apply PreservingAdd.unique_bits
      · simp [putIndex_length,Nat.min_eq_left len,← sz]
      · exact PaddedIndex.index_value i
    refine ⟨i,r.drop x.length,?_⟩
    rw [← List.nil_append (r.drop x.length),putIndex_append,List.reverse_inj.mp eq,
      List.take_append_drop]
  · rintro ⟨i,t,rfl⟩
    have len : (putIndex i []).length = x.length := by simp [putIndex_length,sz]
    rw [← List.nil_append t,putIndex_append]
    unfold valid
    rw [← len,List.take_left,PaddedIndex.index_value,List.length_append]
    have := i.isLt
    omega

def agree := Prog.atom fun i c =>
  let b := !c.home && i == c.top
  {write := c,flag := b,take := b}

def below := Prog.atom fun i c =>
  {write := c,flag := i == some false || c.top == some true}

def compareBody := seq left agree
def compareTail := Prog.branch below (copyFrom false) (returnFlag false)
def compareField := seq (.loop compareBody) compareTail

variable {w r x y : Word} {B : Nat}

theorem prepend {p q : Prog} {s t u : State} {b : Bool} {v z : Word}
    (h : Run w B p s t true v) (g : Run w B (seq (.loop p) q) t u b z) :
    Run w B (seq (.loop p) q) s u b (v ++ z) := by
  unfold seq at g
  cases g with
  | branch a c =>
    rw [← List.append_assoc]
    cases a with
    | done k => exact thenRun (.more h (.done k)) c
    | more k t => exact thenRun (.more h (.more k t)) c

/-- A failed field can leave a shorter suffix. The caller must stop immediately. -/
theorem compare_run (u l : Word) (e : x = u ++ l) (nz : 0 < u.length) (h : x.length ≤ B) :
    ∃ t, Run w B compareField (point r x y u.length) (base t x y) (decide (valid u r)) [] ∧
      (valid u r → t = r.drop u.length) := by
  induction n : u.length generalizing u r l with
  | zero => omega
  | succ n ih =>
    obtain ⟨z,b,rfl⟩ : ∃ z b, u = z ++ [b] := by
      cases eq : u.reverse with
      | nil => simp at eq; subst u; contradiction
      | cons b z => exact ⟨z.reverse,b,by simpa using congrArg List.reverse eq⟩
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.succ.injEq] at n
    subst n
    rw [List.append_assoc,List.singleton_append] at e
    subst x
    let X := z ++ b :: l
    have le : z.length ≤ B := by simp at h; omega
    have getB : (bank true X y z.length).top = some b := by simp [bank,X]
    have L := left_run (w := w) (r := r) (x := X) (y := y) z.length le
    by_cases same : 0 < z.length ∧ r.head? = some b
    · obtain ⟨r',rfl⟩ : ∃ t, r = b :: t := by
        cases r with
        | nil => simp at same
        | cons a r => simp at same; exact ⟨r,by rw [same.2]⟩
      have A : Run w B agree (point (b :: r') X y z.length) (point r' X y z.length) true [] := by
        have g := Run.atom (s := point (b :: r') X y z.length) (B := B) (w := w)
          (r := fun i c => let q := !c.home && i == c.top
                           {write := c,flag := q,take := q})
          (a := {write := bank true X y z.length,take := true})
          (by simp [point,getB,atHome,Nat.ne_of_gt same.1]) le
        simpa [advance,point,Transducer.move,agree] using g
      obtain ⟨t,g,d⟩ := ih (r := r') z (b :: l) rfl same.1 rfl
      have eq : valid (z ++ [b]) (b :: r') ↔ valid z r' := by
        rw [valid_cons]; cases b <;> simp [valid]
      refine ⟨t,?_,by simpa [eq] using d⟩
      simp only [eq]
      exact prepend (p := compareBody) (thenRun L A) g
    · have ag : Run w B agree (point r X y z.length) (point r X y z.length) false [] := by
        apply plain le
        simp [point,getB,atHome]
        grind
      have done := Run.done (thenRun L ag)
      have test : Run w B below (point r X y z.length) (point r X y z.length)
          (r.head? == some false || some b == some true) [] :=
        plain le (by simp [point,getB])
      cases q : (r.head? == some false || some b == some true) <;> rw [q] at test
      · have bad : ¬ valid (z ++ [b]) r := by
          cases r with
          | nil => simp [valid]
          | cons a r => rw [valid_cons]; cases a <;> cases b <;> simp at q ⊢
        simp only [bad,decide_false]
        exact ⟨_,thenRun done (no test (thenRun (back_run _ _ _ _ le) (skip (Nat.zero_le _) false))),by simp⟩
      · have eq : valid (z ++ [b]) r ↔ z.length < r.length := by
          cases r with
          | nil => simp [valid]
          | cons a r =>
            rw [valid_cons]
            cases a <;> cases b <;> simp at q same ⊢ <;> try rw [same]; simp [valid,value]
            omega
        refine ⟨r.drop (z.length+1),?_,fun _ => rfl⟩
        simp only [eq]
        exact thenRun done (yes test (copy_run false _ le))

end ATL.Complexity.Serial
