import ATL.Complexity.RankPredecessor
import ATL.Complexity.MenuCall

/-! Division-free comparison on the digits maintained by MenuCarry.
Each coalition bit selects equality of the corresponding spent counts. -/
namespace ATL.Complexity.DigitAgreement
open Encoding MenuLayout MenuSweep MenuOrdinal RankAgreement

variable {k : Nat}

def field (f : Nat × Bool) := (0,f.1-1)

theorem shape (d : Menus k) (c : Fin k → Bool) : (stream d c).map field = fresh d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fresh,← ih (tailMenus d) (fun u => c u.succ)]
    simp [stream,List.finRange_succ,List.map_map,tailMenus,Function.comp_def,field]

def check : List Bool → Digits → Digits → Bool
  | [],[],[] => true
  | b::bs,(i,_)::ds,(j,_)::es => (!b || i == j) && check bs ds es
  | _,_,_ => false

theorem fold (fs : List (Nat × Bool)) (ds es : Digits)
    (pos : ∀ f ∈ fs, 0 < f.1)
    (h : reset ds = fs.map field) (g : reset es = fs.map field) (b : Bool) :
    fs.foldl tick (value ds,value es,b) = (0,0,b && check (fs.map Prod.snd) ds es) := by
  induction fs generalizing ds es b with
  | nil =>
    cases ds <;> cases es <;> simp_all [reset,check,value]
  | cons f fs ih =>
    obtain ⟨m,c⟩ := f
    cases ds with
    | nil => simp [reset] at h
    | cons x ds =>
      cases es with
      | nil => simp [reset] at g
      | cons y es =>
        obtain ⟨i,a⟩ := x
        obtain ⟨j,r⟩ := y
        simp only [reset,List.map_cons,List.cons.injEq,field,Prod.mk.injEq] at h g
        have p : 0 < m := pos (m,c) (by simp)
        have l : i+a+1 = m := by omega
        have u : j+r+1 = m := by omega
        rw [List.foldl_cons,value,value,l,u,digit m _ _ i j (by omega) (by omega),
          ih ds es (fun v mem => pos v (List.mem_cons_of_mem _ mem)) h.2 g.2]
        simp [check,Bool.and_assoc]

def mask (c : Fin k → Bool) := ((List.finRange k).map c).reverse

theorem correct {d : Menus k} (c : Fin k → Bool) {ds es : Digits}
    (h : Ready d ds) (g : Ready d es) :
    check (mask c) ds es = agrees d c (value ds) (value es) := by
  have pos : ∀ f ∈ stream d c, 0 < f.1 := by
    intro f m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact (d i).property
  have a := fold (stream d c) ds es pos (h.trans (shape d c).symm)
    (g.trans (shape d c).symm) true
  rw [agrees,a]
  simp [mask,stream,Function.comp_def]

end ATL.Complexity.DigitAgreement
