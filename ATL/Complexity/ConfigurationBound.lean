import ATL.Complexity.WorkSpace
import ATL.Complexity.Numbering

/-! A halting transducer cannot repeat an internal configuration. Count
the bounded work tape separately from the write-only output. -/
namespace ATL.Complexity

def Numbering.tuple {α : Type} {b : Nat} (e : Numbering α b) :
    (s : Nat) → Numbering (Fin s → α) (b^s)
  | 0 => Numbering.unit.transport (fun _ => ()) (fun _ i => Fin.elim0 i)
      (fun _ => funext fun i => Fin.elim0 i) (fun _ => rfl)
  | s+1 => by
    rw [Nat.pow_succ]
    exact ((tuple e s).prod e).transport
      (fun f => (fun i => f i.succ, f 0))
      (fun p i => match i with
        | ⟨0,_⟩ => p.2
        | ⟨j+1,h⟩ => p.1 ⟨j,Nat.lt_of_succ_lt_succ h⟩)
      (fun _ => funext (Fin.cases rfl (fun _ => rfl))) (fun _ => rfl)

namespace Transducer
variable {n a : Nat} (M : Transducer n a) {w : List Bool}

private def letter : Symbol a → Fin (3+a)
  | .blank => ⟨0,by omega⟩
  | .input false => ⟨1,by omega⟩
  | .input true => ⟨2,by omega⟩
  | .work i => ⟨3+i.val,by omega⟩

private theorem letter_inj {x y : Symbol a} (e : letter x = letter y) : x = y := by
  have v := congrArg Fin.val e
  rcases x with _|(_|_)|i <;> rcases y with _|(_|_)|j <;>
    simp [letter] at v ⊢ <;> first | omega | exact Fin.ext (by omega)

def capacity (n a m s : Nat) := n * ((m+2) * (s * (3+a)^s))

private def codes (n a m s : Nat) :
    Numbering (Fin n × Fin (m+2) × Fin s × (Fin s → Fin (3+a))) (capacity n a m s) :=
  open Numbering in
  (fin n).prod ((fin (m+2)).prod ((fin s).prod ((fin (3+a)).tuple s)))

private def snapshot (c : Internal n a w) (s : Nat) (h : c.head < s) :=
  (c.control,c.input,(⟨c.head,h⟩ : Fin s),fun j : Fin s => letter (c.tape j.val))

private theorem snapshot_inj {c d : Internal n a w} {s : Nat}
    (hc : c.head < s) (hd : d.head < s)
    (bc : ∀ j, s ≤ j → c.tape j = .blank) (bd : ∀ j, s ≤ j → d.tape j = .blank)
    (e : snapshot c s hc = snapshot d s hd) : c = d := by
  simp only [snapshot,Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨q,i,h,f⟩ := e
  have tape : c.tape = d.tape := by
    funext j
    by_cases hj : j < s
    · exact letter_inj (congrFun f ⟨j,hj⟩)
    · rw [bc j (by omega),bd j (by omega)]
  cases c
  cases d
  simp_all

/-- Count all configurations through the first halt, including time zero. -/
theorem time_bound {t s : Nat} (halt : M.FirstHalt w t) (limit : M.space w t ≤ s) :
    t+1 ≤ capacity n a w.length s := by
  have within (i : Fin (t+1)) : M.space w i.val ≤ s :=
    Nat.le_trans (M.space_mono (Nat.le_of_lt_succ i.isLt)) limit
  have head (i : Fin (t+1)) : (M.run w i.val).head < s :=
    Nat.lt_of_lt_of_le (M.head_lt ..) (within i)
  have blank (i : Fin (t+1)) (j : Nat) (h : s ≤ j) :=
    M.blank_outside w i.val j (Nat.le_trans (within i) h)
  let N := codes n a w.length s
  let code := fun i : Fin (t+1) => N.encode (snapshot (M.run w i.val) s (head i))
  have inj {i j : Fin (t+1)} (e : code i = code j) : i = j := by
    have eq := congrArg N.decode e
    simp only [code, Numbering.decode_encode] at eq
    have same := snapshot_inj (head i) (head j) (blank i) (blank j) eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|r|gt
    · exact (M.no_repeat halt lt (by omega) same).elim
    · exact r
    · exact (M.no_repeat halt gt (by omega) same.symm).elim
  have nd : ((List.finRange (t+1)).map code).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (inj e)) (List.nodup_finRange _))
  have sub : (List.finRange (t+1)).map code ⊆ List.finRange (capacity n a w.length s) :=
    fun {_} _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

private theorem power_budget (m c : Nat) :
    2^(c * (m+2).log2) ≤ (m+2)^c := by
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

theorem capacity_poly (n a m c : Nat) :
    capacity n a m (c * (m+2).log2) ≤ (m+2)^(n + (1 + (c + c*(3+a)))) := by
  let s := c * (m+2).log2
  have two : 2^s ≤ (m+2)^c := power_budget m c
  have alphabet : (3+a)^s ≤ (m+2)^(c*(3+a)) := by
    calc
      _ ≤ (2^(3+a))^s := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = (2^s)^(3+a) := Nat.pow_right_comm ..
      _ ≤ _ := by rw [Nat.pow_mul (m+2) c]; exact Nat.pow_le_pow_left two _
  have ctrl : n ≤ (m+2)^n :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)
  have size : s ≤ (m+2)^c := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) two
  rw [Nat.pow_add, Nat.pow_add (m+2) 1, Nat.pow_add (m+2) c, Nat.pow_one]
  exact Nat.mul_le_mul ctrl (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul size alphabet))

theorem Computes.poly_time {M : Transducer n a} {f : List Bool → List Bool} {c : Nat}
    (h : M.Computes f (fun m => c * (m+2).log2)) (w : List Bool) :
    ∃ t, M.FirstHalt w t ∧ t+1 ≤ (w.length+2)^(n + (1 + (c + c*(3+a)))) ∧
      M.output w t = f w := by
  obtain ⟨t,halt,s,out⟩ := h w
  exact ⟨t,halt,Nat.le_trans (M.time_bound halt s) (capacity_poly ..),out⟩

end Transducer

theorem LogSpaceMap.poly_length {f : List Bool → List Bool} (h : LogSpaceMap f) :
    ∃ k : Nat, ∀ w, (f w).length < (w.length+2)^k := by
  obtain ⟨n,a,M,c,hM⟩ := h
  refine ⟨n + (1 + (c + c*(3+a))),fun w => ?_⟩
  obtain ⟨t,_,time,out⟩ := hM.poly_time w
  rw [← out]
  exact Nat.lt_of_le_of_lt (M.output_length w t) time

end ATL.Complexity
