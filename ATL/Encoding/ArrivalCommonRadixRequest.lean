import ATL.Encoding.ArrivalCommonRadixFrame

/-! Specialization to the actual row tape just past the labels. The
two player counters depend only on the signature and position. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Select
open Setup

theorem count {k : Nat} (d : Menus k) : (radices d).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [radices,List.length_cons,ih]

theorem raw_eq {k : Nat} (d : Menus k) (a : Fin k) (i b n : Nat) :
    raw (Source.operands d a i b n) = Source.headers (radices d) := by
  have e : (d a).val - 1 + 1 = (d a).val := Nat.sub_add_cancel (d a).property
  have h := congrArg Source.headers (Source.cut d a)
  simp only [Source.headers,List.flatMap_append,List.flatMap_cons,← putHeader_append,
    List.nil_append] at h
  simp only [raw,Source.operands,e,Source.headers]
  exact h.symm

def start (m : Word) (k a i b n : Nat) (v : Word) :=
  st .pre m [] a (k-(a+1)) i b (indexWidth n) [] [] [] [] [] v

theorem start_eq {k : Nat} (d : Menus k) (a : Fin k) (i b n : Nat) (u v : Word) :
    start (Source.headers (radices d) ++ u) k a.val i b n v =
      boot (Source.operands d a i b n) u v := by
  rw [boot,src,raw_eq]
  simp only [start,Source.operands,List.length_take,List.length_drop,count,
    Nat.min_eq_left (Nat.le_of_lt a.isLt)]

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

def input (u : Word) := ((x.rows s).bits ++ u).drop x.atoms.val

theorem input_eq (u : Word) :
    input x s u = Source.headers (radices (x.rows s).menus) ++ Source.rest (x.rows s) u := by
  simp only [input,GameRow.bits,Source.heads,List.append_assoc,Source.rest]
  rw (occs := .pos [1]) [← show (x.rows s).labels.toList.length = x.atoms.val from Vector.length_toList]
  rw [List.drop_left]

def initial (u v : Word) :=
  start (input x s u) x.players.val a.val i.val (Direct.base x s) x.game.copies.length v

theorem request (u v : Word) :
    let t := 2*steps (args x s a i)
    let z := Local.install (initial x s a i u v)
    Local.after prog t z =
      Local.install (result (input x s u) (RadixRow.code (.cell (RadixRow.request x s a i)) ++ v)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have h := physical (Source.operands (x.rows s).menus a i.val (Direct.base x s)
    x.game.copies.length) (Source.rest (x.rows s) u) v
  rw [src,raw_eq,← start_eq] at h
  simp only [initial,input_eq]
  exact h

theorem drain_eq (p : Args) : drainCost p = 2*p.source.length+4 := by
  have h : p.source = chunk p.pre 0 ++ (chunk p.post 0 ++
      (chunk (p.index::p.post) p.base ++ chunk (p.other::p.post) 0)) := by
    rw [Args.source,chunks,chunks p.post,chunks (p.index::p.post)]
    rfl
  rw [h]
  simp only [drainCost,drainTime,List.length_reverse,List.length_append]
  omega

theorem ledger (p : Args) :
    steps p = readTime p + 2*(Source.frame p).length + 3 := by
  rw [steps,drain_eq,Source.frame,List.length_cons,putHeader_length,RadixRow.frame_length,
    List.length_reverse]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.Select
