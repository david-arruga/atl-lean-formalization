import ATL.Complexity.FlatRowTruth

/-! Root truth for arbitrary Boolean combinations, then exact tight satisfiability in a finite model of bounded traces. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem rootTruth (d : 2 ≤ N) (h : f.decode.Faithful σ) (r : ready R N σ f x Z)
    (l : flat R f) (a : coherent k p (tree f) x)
    (g : Tree k p) (t : Word) (sub : windows g t ⊆ windows f []) :
    value p x (putTree g t) ↔ eval R σ (chain d n f x Z) g none := by
  induction g generalizing t with
  | atom i => exact (atomLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..)))
  | neg g ih =>
    exact ((negLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..)))).trans
      (not_congr (ih t (fun _ b => sub (List.mem_cons.mpr (.inr b)))))
  | disj g j ih jh =>
    exact ((disjLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..)))).trans
      (or_congr (ih _ (fun _ b => sub (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl b))))))
        (jh _ (fun _ b => sub (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr b)))))))
  | _ =>
    rw [← sense_eq R σ _ none _ t]
    exact maskedTruth R d h r l (sub (atRoot ..)) (by simp [maskTag,tagAt,putTree])

def bounded (d : 2 ≤ N) (f : Tree k p) :=
  ∃ (n : Nat) (σ : Fin k → Fin n), 0 < n ∧ f.decode.Faithful σ ∧ ¬ f.decode.HasOutsider σ ∧
    ∃ (x : Word) (Z : Profile n (tree f) → Word), eval R σ (chain d n f x Z) f none

theorem construct (d : 2 ≤ N) (l : k+1 ≤ N) (room : base (tree f)+base (tree f) ≤ N*N)
    (a : condition R k p (tree f) N) : flat R f ∧ bounded R d f := by
  obtain ⟨x,_,v⟩ := a
  obtain ⟨z,_,u,⟨i,name⟩,root,e,g,_⟩ := v (List.replicate (N^3) false) (by simp)
  have flat := (flat_iff R f []).mp u
  have pos := List.length_pos_of_mem ((f.mem_namedPlayers i).mpr ((named_eq ..).mp name))
  obtain ⟨σ,h,b,_⟩ := f.compact_exact pos
  have answer (j : Profile f.namedPlayers.length (tree f)) :
      ∃ z y, speaks σ f j y ∧ accept R k p N (tree f) x y z := by
    obtain ⟨y,m,c⟩ := send σ f j l room
    obtain ⟨z,_,t⟩ := v y m
    exact ⟨z,y,c,t⟩
  let Z := fun j => (answer j).choose
  have r : ready R N σ f x Z := fun j => (answer j).choose_spec
  have ax : coherent k p (tree f) x := by rw [← e]; exact g ⟨0,by omega⟩
  exact ⟨flat,_,σ,pos,h,b,x,Z,
    (rootTruth R d h r flat ax f [] (List.Subset.refl _)).mp root⟩

theorem backward (d : 2 ≤ N) (l : k+1 ≤ N) (room : base (tree f)+base (tree f) ≤ N*N)
    (a : condition R k p (tree f) N) : flat R f ∧ tight R f := by
  obtain ⟨flat,n,σ,pos,h,b,x,Z,u⟩ := construct R d l room a
  exact ⟨flat,n,σ,pos,h,b,_,chain d n f x Z,none,u⟩

end ATL.Complexity.FlatSAT.Temporal
