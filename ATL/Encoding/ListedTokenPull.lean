import ATL.Encoding.ListedTrace

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

def skipMask : Nat → Word → Trace Nat
  | 0, u => ⟨(some (1,u),1),0,0⟩
  | _+1, [] => ⟨(none,1),0,0⟩
  | n+1, _ :: u =>
    let t := skipMask n u
    ⟨t.out,t.bits+1,0⟩

theorem skip_spec (k : Nat) (u : Word) :
    skipMask k u = ⟨(if k ≤ u.length then some (1,u.drop k) else none,1),min k u.length,0⟩ := by
  induction k generalizing u with
  | zero => simp [skipMask]
  | succ k ih =>
    cases u with
    | nil => simp [skipMask]
    | cons b u =>
      simp only [skipMask,ih,List.length_cons,Nat.succ_le_succ_iff,List.drop_succ_cons]
      congr 1
      omega

def payload {α : Type} (n : Nat) (t : Trace α) : Trace Nat :=
  ⟨(t.out.1.map (fun v => (n,v.2)),1),t.bits,0⟩

theorem mask_ok (k n : Nat) (u : Word) : Sound 0 u
    (attempt ((RowScan.mask k u).map fun v => (n,v))) (payload n (skipMask k u)) := by
  simp only [payload,skip_spec,RowScan.mask,attempt]
  split <;> constructor <;> simp
  all_goals omega

theorem atom_ok (p : Nat) (u : Word) : Sound 0 u
    (attempt ((readIndex p u).map fun v => (0,v.2))) (payload 0 (dest p u)) := by
  have h := dest_ok p u
  constructor
  · simp only [payload,h.erase]; rfl
  · exact Nat.zero_le _
  · exact h.reads
  · intro a r e
    obtain ⟨⟨b,v⟩,hb,hv⟩ := Option.map_eq_some_iff.mp e
    cases hv
    exact h.exactBits b v hb

def tagCost (t : Trace Nat) : Trace Nat := { t with bits := t.bits + 3 }

theorem tag_ok {a b c : Bool} {u : Word} {x : Run Nat} {t : Trace Nat}
    (h : Sound 0 u x t) : Sound 0 (a :: b :: c :: u) x (tagCost t) := by
  constructor
  · exact h.erase
  · simpa [tagCost] using h.space
  · simpa [tagCost] using h.reads
  · intro n v e
    have := h.exactBits n v e
    simp only [tagCost,List.length_cons]
    omega

def token (k p : Nat) : Word → Trace Nat
  | false :: false :: false :: u => tagCost (payload 0 (dest p u))
  | false :: false :: true :: u => ⟨(some (1,u),1),3,0⟩
  | false :: true :: false :: u => ⟨(some (2,u),1),3,0⟩
  | false :: true :: true :: u | true :: false :: false :: u =>
    tagCost (payload 1 (skipMask k u))
  | true :: false :: true :: u => tagCost (payload 2 (skipMask k u))
  | _ :: _ :: _ :: _ => ⟨(none,1),3,0⟩
  | [_,_] => ⟨(none,1),2,0⟩
  | [_] => ⟨(none,1),1,0⟩
  | [] => ⟨(none,1),0,0⟩

theorem token_ok (k p : Nat) (u : Word) :
    Sound 0 u (attempt (TreeScan.token k p u)) (token k p u) := by
  match u with
  | false :: false :: false :: r => exact tag_ok (atom_ok p r)
  | false :: true :: true :: r | true :: false :: false :: r => exact tag_ok (mask_ok k 1 r)
  | true :: false :: true :: r => exact tag_ok (mask_ok k 2 r)
  | false :: false :: true :: _ | false :: true :: false :: _ =>
    constructor <;> simp [TreeScan.token,attempt,token] <;> omega
  | true :: true :: _ :: _ =>
    constructor <;> simp [TreeScan.token,attempt,token]
  | [a,b] => cases a <;> cases b <;> constructor <;> simp [TreeScan.token,attempt,token]
  | [a] => cases a <;> constructor <;> simp [TreeScan.token,attempt,token]
  | [] => constructor <;> simp [TreeScan.token,attempt,token]

def syntaxT (k p : Nat) : Nat → Nat → Word → Trace Bool
  | _, 0, u => pureT u.isEmpty u
  | 0, _+1, u => pureT false u
  | t+1, m+1, u => seqT (token k p u) fun a => syntaxT k p t (m+a)

theorem syntax_ok (k p t m : Nat) (u : Word) :
    Sound 0 u (GameCost.syntaxPass k p t m u) (syntaxT k p t m u) := by
  induction t generalizing m u with
  | zero => cases m <;> exact done ..
  | succ t ih =>
    cases m with
    | zero => exact done ..
    | succ m =>
      rw [syntaxT,GameCost.syntaxPass]
      exact join (token_ok k p u) fun a v => ih (m+a) v

end ATL.Encoding.Listed.Wire.Pull
