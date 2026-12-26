import ATL.Satisfiability.TreeBits

/-! A direct Boolean nonemptiness test on typed ATL inputs. No translation
to a model enumeration or an independent satisfiability oracle is used. -/
namespace ATL.TreeAutomaton.Eval
open AlternatingTree FinalTree
variable {n k p : Nat}

def request (f : InputFormula n p) (q : Code n p) (t : Table (Code n p) (k^n))
    (i : Dir n k) (x : Code n p) :=
  (signed f).contains x && t.contains (q,i,x) &&
    (decide (x.2.decode.nodeCount < q.2.decode.nodeCount) || decide (x = q))

def data (hk : 0 < k) (f : InputFormula n p) : Data (Bits p) (Code n p) (k^n) where
  states := signed f
  alphabet := bits p
  start := (false,f)
  good := good
  test q a t := eval hk a (request f q t) q.1 q.2

noncomputable def coding (k : Nat) (f : InputFormula n p) :
    Coding (machine k false f.decode) (Bits p) (Code n p) where
  encode := pack
  decode := unpack
  read := read
  write a := open Classical in fun i => decide (a i)
  left := unpack_pack
  right := pack_unpack
  letters a := by funext i; simp [read]
  alphabet := bits p
  covers := bits_cover

theorem member (f : InputFormula n p) (s : State n p) :
    pack s ∈ signed f ↔ s ∈ states f.decode := by
  rw [← signed_map,List.mem_map]
  refine ⟨?_,fun a => ⟨s,a,rfl⟩⟩
  rintro ⟨y,h,e⟩
  have b : y = s := by simpa only [unpack_pack] using congrArg unpack e
  exact b ▸ h

theorem request_iff (f : InputFormula n p) (q : Code n p) (t : Table (Code n p) (k^n))
    (i : Dir n k) (s : State n p) :
    request f q t i (pack s) = true ↔
      (s ∈ states f.decode ∧ family t q (i,pack s)) ∧ allowed (unpack q) (i,s) := by
  have eq : pack s = q ↔ s = unpack q :=
    ⟨fun h => by rw [← h,unpack_pack],fun h => by rw [h,pack_unpack]⟩
  have b : (pack s).2.decode = s.2 := congrArg Prod.snd (unpack_pack s)
  simp only [request,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,b,eq,member]
  rfl

theorem represents (hk : 0 < k) (f : InputFormula n p) :
    (data hk f).Represents (coding k f).recode := by
  refine ⟨(signed_map f).symm,rfl,(pack_unpack (false,f)).symm,good_iff,?_⟩
  intro q a t
  change eval hk a (request f q t) q.1 q.2 = true ↔ _
  rw [eval_iff,Coding.transition]
  change _ ↔ Satisfies ((machine k false f.decode).transition (unpack q) (read a))
    (fun z => family t q (z.1,pack z.2))
  rw [transition_spec,row]
  have e : (fun i c g => request f q t i (pack (c,g)) = true) =
      (fun i c g => ((c,g) ∈ states f.decode ∧ family t q (i,pack (c,g))) ∧
        allowed (unpack q) (i,c,g)) :=
    funext fun i => funext fun c => funext fun g => propext (request_iff f q t i (c,g))
  rw [e]
  rfl

theorem correct (hk : 0 < k) (f : InputFormula n p) :
    (data hk f).nonemptyB = true ↔ ∃ V, (machine k false f.decode).Accepts V :=
  (represents hk f).correct.trans (coding k f).equivalent

def decideSAT (f : InputFormula n p) :=
  (data (uniformMoves_pos n f.decode.nodeCount) f).nonemptyB

theorem decideSAT_iff (players : 0 < n) (f : InputFormula n p) :
    decideSAT f = true ↔ Model.Moore.ConcurrentSat players f.decode :=
  (correct _ f).trans (satisfiable players f.decode).symm

end ATL.TreeAutomaton.Eval
