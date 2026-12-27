import ATL.Complexity.MarkerWideScan

/-! A sufficient remaining obligation for SAT-022. Supply the canonical EXPTIME source word as a polynomial stack output instead of composing arbitrary transducers. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}
namespace Single
open FixedMask
variable (k : Nat)

theorem fragmentEmit (a : Num C d) (hp : ∀ i, 0 < d i) (g : Emit C w) :
    Emit C (fun i => fragmentAt k (d i) (w i)) := by
  have r := (Destination.read a hp (FlatSAT.tailRead g)).2.1
  have e := enumerate (plus r (constant C 1)) (f:=fun _ _ => unitStep k) (fixed _ _)
  exact chooseWord (FlatSAT.tagTest g false false false)
    (append (append (fixed _ _) e) (fixed _ _))
    (chooseWord (FlatSAT.tagTest g false false true) (fixed _ _)
    (chooseWord (FlatSAT.tagTest g false true false) (fixed _ _)
    (chooseWord (FlatSAT.tagTest g false true true) (fixed _ _) (fixed _ _))))

noncomputable def direct (w : Word) := header k ++
  scan (Checked.atoms w).val (FlatSAT.payloadOf w) (fragmentAt k (Checked.atoms w).val)

theorem directEmit (g : Emit C w) : Emit C (fun i => direct k (w i)) := by
  obtain ⟨_,n,v⟩ := Checked.dimension (Checked.dimension g).2.2
  have hp := fun i => (Checked.atoms (w i)).property
  have r := FlatSAT.probes (constant C 1) n hp v
  exact append (fixed C _) (emit n hp v (P:=fun i => fragmentAt k (Checked.atoms (w i)).val)
    (fragmentEmit k (lift (size v) n) (fun u => hp u.1) r))

theorem direct_eq (f : F p) (h : Small f) :
    direct k (SerialHardness.code f) = SerialMaps.wide k (reduce f) := by
  obtain ⟨_,_,_,a,b⟩ := codeFields f
  rw [direct,a,b,scan_eq,emitTree k f h,headText]

def SourcePort :=
  ∀ {n a : Nat} (M : Machine n a) (d : Nat), ∃ i j l, Emit (source i j l) (HardWriter.target M d)

theorem join_of_port (port : SourcePort) : Joined k := by
  intro n a M d
  obtain ⟨i,j,l,g⟩ := port M d
  have b := directEmit k g
  have eq (w : Word) : direct k (HardWriter.target M d w) =
      SerialMaps.wide k (reduce (HardReduction.encode M w ((w.length+2)^d))) :=
    direct_eq k _ (fragment M _ _ w)
  simp only [eq] at b
  apply Implicit.Projection.port ((source_iff i j l _).mp b)
  exact FlatSAT.nonempty _

end Single

end ATL.Complexity.Marker
