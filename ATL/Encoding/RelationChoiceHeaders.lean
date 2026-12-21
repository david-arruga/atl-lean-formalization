import ATL.Encoding.RelationChoicePreamble

/-! A physical writer up to the first left label. The clock and scratch
registers are restored before the first row starts. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble
open ATL.Complexity ClaimGame ClaimGame.Stream QuadraticOutput
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch

def bits (n a H : Nat) :=
  putHeader 1 [] ++ putHeader (entryCount n a H + 1) [] ++
    putHeader (vertexCount n a H) [] ++ List.replicate (indexWidth (vertexCount n a H)) false

def cut (n a H : Nat) :=
  2 + (entryCount n a H + 2) + (vertexCount n a H + 1) + indexWidth (vertexCount n a H)

theorem bits_length (n a H : Nat) : (bits n a H).length = cut n a H := by
  simp only [bits,cut,List.length_append,putHeader_length,List.length_replicate,List.length_nil]

variable {n a H : Nat} (M : Machine n a) (B : ClaimGame.Board n a H)

def table {p : Block.Positive} {q : Nat} (X : Serial.Graph p q) :=
  (Wire.rows Serial.one p (source (Serial.board X)).states).bits (Serial.board X).rows

theorem framing {p : Block.Positive} {q : Nat} (X Y : Serial.Graph p q) :
    pair.bits (Serial.instanceOf X Y) =
      (putHeader 1 [] ++ (putHeader p.val [] ++ (putHeader q [] ++
        (putIndex X.start [] ++ table X)))) ++
      ([true] ++ (putHeader q [] ++ (putIndex Y.start [] ++ table Y))) := rfl

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  table X ++ [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ table Y

theorem split : output M B = bits n a H ++ rest M B := by
  have zero : putIndex (sideGraph M B false).start [] =
      List.replicate (indexWidth (vertexCount n a H)) false :=
    RootIndex.zero_index _ rfl
  rw [bits,rest,← zero,output,framing]
  simp only [List.append_assoc]

theorem take : (output M B).take (cut n a H) = bits n a H := by
  rw [split,← bits_length,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

def machine (n a c k : Nat) :=
  let T := (ClaimInit.machine c k).chain (FixedOutput.machine 1 (putHeader 1 []))
  let U := unary T k (atoms n a)
  zeroField (unary U k (verticesAt n a 15)) k (verticesAt n a 14)

theorem ready (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let H := deadline k w.length
      2 * vertexCount n a H < 2^widthAt c w ∧
      ∃ v, I.FirstHalt w v ∧ I.space w v ≤ (4+5*(3*c+2))*(w.length+2).log2 ∧
        Done (machine n a c k) c k w (I.run w v).tape (I.space w v) (bits n a H) := by
  obtain ⟨b,h⟩ := room n a
  obtain ⟨c,all⟩ := ClaimInit.first_claim b 0 k
  refine ⟨c,fun w => ?_⟩
  let H := deadline k w.length
  obtain ⟨cap,v,hv,pos,head,r,out,bound⟩ := all w
  have twice := Nat.lt_of_le_of_lt (h H) cap
  have fit : vertexCount n a H < 2^widthAt c w := by omega
  refine ⟨twice,v,hv,bound,?_⟩
  let I := ClaimInit.machine c k
  have init : Done I c k w (I.run w v).tape (I.space w v) [] :=
    ⟨r,v,hv,out,pos,head,rfl,rfl⟩
  have first := init.fixed (putHeader 1 [])
  have second := first.unary (atoms n a) (by
    rw [atoms_eq]; exact Nat.lt_of_le_of_lt (sizes n a H).2 fit)
  have third := second.unary (verticesAt n a 15) (by rw [vertices_eq]; exact fit)
  have last := third.zeroField (verticesAt n a 14) (by
    rw [pred_eq]; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) fit)
  rw [digits,vertices_eq,atoms_eq,List.nil_append] at last
  exact last

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take (cut n a (height k w))) := by
  obtain ⟨c,all⟩ := ready n a k
  refine ⟨_,1,machine n a c k,4+5*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,_,bound,_,d,halt,out,_,_,_,space⟩ := all w
  exact ⟨d,halt,Nat.le_trans (Nat.le_of_eq space) bound,
    out.trans (take M (M.circle (height k w) w)).symm⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble
