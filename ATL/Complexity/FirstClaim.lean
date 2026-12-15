import ATL.Complexity.SinkRows
import ATL.Complexity.RootBatch

/-! Time-zero rows have a constant successor for all triple choices. -/
namespace ATL.Complexity.FirstClaim
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c r b : Nat} {w : Word} {M : Transducer r 1}

def origin (H : Nat) : Circular.Index H := ⟨0,PairTraversal.width_pos _⟩

def first (n a H : Nat) : StateId n a H :=
  (states n a H).encode (.claim 0 (origin H) ⟨.blank,none⟩)

theorem first_number : (first n a H).val = 3 := by
  rw [first,ClaimAdvance.claim_number]
  simp only [origin,Nat.mul_zero,Fin.val_zero,Nat.zero_add]
  rfl

theorem order (n a H : Nat) :
    ClaimRows.indices n a H = first n a H :: (ClaimRows.indices n a H).tail := by
  obtain ⟨tail,eq⟩ := RootTarget.split_zero (ClaimRows.positive n a H)
  have e : ClaimRows.globalId (n := n) (a := a) (H := H) ⟨0,ClaimRows.positive n a H⟩ =
      first n a H := Fin.ext first_number.symm
  rw [ClaimRows.ordered,eq,List.map_cons,e,List.tail_cons]

theorem mismatch (D : Machine n a) (H : Nat) (w : Word) :
    (D.circle H w).seed (origin H) ≠ ⟨.blank,none⟩ := by
  intro eq
  have bad : some D.start = none := congrArg Cell.control eq
  contradiction

def header (n a : Nat) : Word :=
  [false] ++ (putHeader (tripleCount n a) [] ++ [true,false])

def targets (n a H : Nat) (win : Bool) : Word :=
  (List.finRange (tripleCount n a)).flatMap fun _ => putIndex (SinkRows.idOf n a H win) []

def row (n a H : Nat) (win : Bool) := header n a ++ targets n a H win

theorem canonical (D : Machine n a) (G : Board n a H) (i : Circular.Index H) (x : Cell n a) :
    ((input D G).rows ((states n a H).encode (.claim 0 i x))).bits =
      row n a H (decide (G.seed i = x)) := by
  rw [row_fields,(states n a H).decode_encode]
  have target_eq (u : Fin (ownerCount (.claim 0 i x))) :
      target D G (.claim 0 i x) u = SinkRows.idOf n a H (decide (G.seed i = x)) := by
    simp only [target,step,SinkRows.idOf,decide_eq_true_eq]
    rfl
  simp only [target_eq]
  rfl

theorem first_row (D : Machine n a) (H : Nat) (w : Word) :
    ((input D (D.circle H w)).rows (first n a H)).bits = row n a H false := by
  rw [first,canonical,decide_eq_false (mismatch D H w)]

def size (n a H : Nat) :=
  tripleCount n a + 4 + tripleCount n a * indexWidth (stateCount n a H)

theorem row_length (win : Bool) : (row n a H win).length = size n a H := by
  have len : (header n a).length = tripleCount n a + 4 := by
    simp [header,putHeader_length]
  rw [row,List.length_append,len,targets,
    RootBatch.length_fixed _ _ (indexWidth (stateCount n a H)),List.length_finRange]
  · rfl
  · intro u; rw [putIndex_length]; rfl

def suffixWord (D : Machine n a) (G : Board n a H) :=
  ((ClaimRows.indices n a H).tail ++ ChallengeRows.indices n a H).flatMap
    (fun j => ((input D G).rows j).bits) ++ payload

theorem split (D : Machine n a) (H : Nat) (w : Word) :
    SinkRows.remaining D (D.circle H w) =
      row n a H false ++ suffixWord D (D.circle H w) := by
  unfold SinkRows.remaining
  rw [order,List.cons_append]
  let rest := ((ClaimRows.indices n a H).tail ++ ChallengeRows.indices n a H).flatMap
    (fun j => ((input D (D.circle H w)).rows j).bits)
  change (((input D (D.circle H w)).rows (first n a H)).bits ++ rest) ++ payload = _
  rw [first_row,List.append_assoc]
  rfl

def program (n a k : Nat) (win : Bool) :=
  series (fun _ => SinkRows.writeIndex n a k win) (List.finRange (tripleCount n a))

def extendRow (M : Transducer r 1) (n a k : Nat) (win : Bool) :=
  (M.chain (FixedOutput.machine 1 (header n a))).chain (program n a k win).runOn

theorem append_row (win : Bool) (firstHalt : M.FirstHalt w b)
    (pos : (M.run w b).input = 0) (head : (M.run w b).head = offset c 5 w)
    (bank : Bank c k w (M.run w b).tape 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let N := extendRow M n a k win
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
      (N.run w d).tape = (M.run w b).tape ∧
      N.output w d = M.output w b ++ row n a (deadline k w.length) win ∧
      N.space w d = M.space w b := by
  have send : Call (0 : Position w) (offset c 5 w) (program n a k win)
      (M.run w b).tape (M.run w b).tape true (targets n a (deadline k w.length) win) :=
    series_run _ _ _ (fun _ => SinkRows.index_run win bank cap)
  obtain ⟨h,out,space,eq⟩ := FixedOutput.chain_word (header n a) firstHalt
  obtain ⟨d,halt,last,o,peak⟩ := chain_run send h
    (by rw [eq]; exact pos) (by rw [eq]; exact head) (by rw [eq])
  rw [out,List.append_assoc] at o
  refine ⟨d,halt,?_,?_,?_,o,peak.trans space⟩
  all_goals unfold extendRow; rw [last]; rfl

def cut (n a H : Nat) := SinkRows.endCut n a H + size n a H

def machine (D : Machine n a) (c k : Nat) :=
  extendRow (SinkRows.machine D c k) n a k false

theorem after_first (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let M := SinkRows.machine D c k
      let N := machine D c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ b d, M.FirstHalt w b ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (cut n a H) ∧
        (N.output w d).length = cut n a H ∧
        streamedWord D k w = N.output w d ++ suffixWord D (D.circle H w) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 5 w ∧
        (N.run w d).tape = (M.run w b).tape ∧ Bank c k w (N.run w d).tape 0 ∧
        N.space w d = M.space w b ∧
        N.space w d ≤ (4+6*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := SinkRows.before_claims D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,b,_,hb,_,len,full,pos,head,_,bank,_,bound⟩ := all w
  obtain ⟨d,h,cursor,home,tape,out,peak⟩ := append_row false hb pos head bank cap
  rw [split,← List.append_assoc,← out] at full
  have sz := congrArg List.length out
  rw [List.length_append,len,row_length] at sz
  refine ⟨cap,b,d,hb,h,?_,sz,full,cursor,home,tape,?_,peak,Nat.le_trans (Nat.le_of_eq peak) bound⟩
  · unfold cut machine
    rw [← sz,full,List.take_left]
  · unfold machine
    rw [tape]
    exact bank

theorem logSpace_prefix (D : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (encodeGame (instanceAt D k w)).take
      (cut n a (deadline k w.length))) := by
  obtain ⟨c,all⟩ := after_first D k
  refine ⟨_,1,machine D c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,_,d,_,halt,out,_,_,_,_,_,_,_,bound⟩ := all w
  rw [streamedWord_eq] at out
  exact ⟨d,halt,bound,out⟩

end ATL.Complexity.FirstClaim
