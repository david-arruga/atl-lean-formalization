import ATL.Complexity.SerialOutput
import ATL.Complexity.TightTarget

/-! SAT-025. Direct translations of arbitrary words of the serial AX/AG
language. Validation is silent. The empty output on rejection is malformed
in all four target languages. No decision procedure for satisfiability is
executed by the writer. -/
namespace ATL.Complexity.Serial
open Encoding SerialMaps HardLogic HardFragment HardWriter

def Prints (q : Prog) (f : Output) : Prop :=
  ∀ {p B : Nat} {r x y : Word} (g : F p), Small g → x.length = indexWidth p → x.length ≤ B →
    Run (SerialHardness.code g) B q (base r x y) (base [] x y) false (f g)

def program (q : Prog) := guard validator q

theorem total {q : Prog} {f : Output} (prints : Prints q f) (w : Word) (B : Nat)
    (pos : 0 < B) (bound : w.length < 2^B) :
    ∃ s, Run w B (program q) (initial w) s false (translate f w) := by
  obtain ⟨r,x,y,b,g,h,k⟩ := validate_word pos bound
  cases b with
  | false =>
    rw [invalid f (fun a => Bool.false_ne_true (h.mpr a))]
    exact ⟨_,abort g (Nat.zero_le _)⟩
  | true =>
    obtain ⟨n,u,eq,tree,sz,le⟩ := k rfl
    obtain ⟨t,a,rfl⟩ := tree_iff.mp tree
    have e : w = SerialHardness.code (candidate t) := eq.trans ((SerialMaps.guard t).mpr a)
    rw [e] at g ⊢
    rw [canonical_map f _ (small t)]
    exact ⟨_,proceed g (prints _ (small t) sz le)⟩

theorem space_bound {q : Prog} {f : Output} (prints : Prints q f) :
    (compiler (program q)).Computes (translate f) (fun n => 3*(n+2).log2) := by
  intro w
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  obtain ⟨s,g⟩ := total prints w ((w.length+2).log2+1) (by omega)
    (Nat.lt_trans (by omega) Nat.lt_log2_self)
  obtain ⟨t,halt,space,out⟩ := sound g
  exact ⟨t,halt,by dsimp; omega,out⟩

theorem wide_prints (k : Nat) : Prints (writeWide k) (wide k) :=
  fun {_ _ _ _ _} => wide_run k

theorem tight_prints : Prints writeTight padded := fun {_ _ _ _ _} => tight_run

theorem wide_space (k : Nat) : LogSpaceMap (translate (wide k)) :=
  ⟨_,_,_,3,space_bound (wide_prints k)⟩

theorem tight_space : LogSpaceMap (translate padded) :=
  ⟨_,_,_,3,space_bound tight_prints⟩

theorem wide_timed (k : Nat) : Timed (translate (wide k)) := ofSpace (wide_space k)

theorem tight_timed : Timed (translate padded) := ofSpace tight_space

theorem fixed_reduction {k : Nat} (pos : 0 < k) :
    Reduces SerialHardness.language (FixedDecision.language k) :=
  ⟨_,wide_timed k,SerialMaps.fixed pos⟩

theorem supplied_reduction : Reduces SerialHardness.language SATInput.language := by
  refine ⟨_,wide_timed 1,fun w => ?_⟩
  exact (suppliedSAT_iff _).symm.trans (SerialMaps.supplied w)

theorem tight_reduction : Reduces SerialHardness.language TightTarget.language :=
  ⟨_,tight_timed,SerialMaps.tight⟩

theorem general_reduction : Reduces SerialHardness.language GeneralHard.language :=
  ⟨_,wide_timed 1,SerialMaps.general⟩

end ATL.Complexity.Serial
