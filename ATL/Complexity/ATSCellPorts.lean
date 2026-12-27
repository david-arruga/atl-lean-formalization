import ATL.Complexity.ATSCellAddress

/-! Extract the raw question, round, certificate and padded reply
vector from an arbitrary sequential packet. Values of the replies
are unrestricted, including histories that could never occur. -/
namespace ATL.Complexity.ATSCell
open Encoding ATSPromise ATSRetained.Family ATSSequential
abbrev Packet := ATSOracleTape.History 4

def packet (x : Packet) := ATSSequential.input x.word x.answers x.index x.cert
def prior (x : Packet) := List.ofFn (earlier x.answers x.index)
def context := rawWords packet

theorem take {X : Type} {C : Context X} {n : X → Nat} {w : X → Word}
    (a : Num C n) (h : Emit C w) : Emit C (fun x => (w x).take (n x)) := by
  have t := sub (ATSRetained.Family.size h) a
  have b : Emit C (fun x => (w x).reverse.drop ((w x).length-n x)) :=
    suffix t (ATSRetained.Family.reverse h) (fun _ => false) true
  simpa only [← List.reverse_take,List.reverse_reverse] using ATSRetained.Family.reverse b

theorem cut {X : Type} {C : Context X} {n : X → Nat} {w : X → Word}
    (a : Num C n) (h : Emit C w) : Emit C (fun x => (w x).drop (n x)) :=
  suffix a h (fun _ => false) true

theorem separate {X : Type} {C : Context X} {u w : X → Word}
    (a : Num C (fun x => (u x).length)) (h : Emit C (fun x => u x ++ w x)) :
    Emit C u ∧ Emit C w := by
  exact ⟨by simpa only [List.take_left] using take a h,by simpa only [List.drop_left] using cut a h⟩

theorem firstZero (w : Word) : Count.amount w = w.findIdx Bool.not := by
  unfold Count.amount
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [Guess.value,List.findIdx_cons,ih]

theorem ports :
    Emit context ATSOracleTape.History.word ∧ Num context (fun x => x.index.val) ∧
    Emit context prior ∧ Emit context ATSOracleTape.History.cert := by
  have a : Emit context packet := ATSRetained.Family.input context (some ())
  unfold packet at a
  simp only [ATSSequential.input,ATSVerifier.prefix_pair] at a
  obtain ⟨n,t⟩ := Header.read a
  obtain ⟨w,d⟩ := separate n t
  have g := power (plus n (constant _ 2)) 4
  simp only [List.append_assoc] at d
  obtain ⟨m,b⟩ := separate (u:=fun x : Packet => List.ofFn (present x.index))
    (by simpa only [List.length_ofFn] using g) d
  have z := (Count.read m).2.2.1
  simp only [firstZero,ATSOracleTape.first_absent] at z
  exact ⟨w,z,separate (u:=prior) (by simpa only [prior,List.length_ofFn] using g) b⟩

theorem timer : Num context context.size :=
  ATSRetained.Family.size (ATSRetained.Family.input context (some ()))

end ATL.Complexity.ATSCell
