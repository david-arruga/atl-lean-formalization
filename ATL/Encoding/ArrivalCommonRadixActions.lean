import ATL.Encoding.ArrivalCommonRadixRepeat

/-! Countdown and prepend. Register restoration permits an arbitrary
number of requests without assuming repeated copies of the configuration. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Repeat
open Setup

def waiting (m f v : Word) (t : Nat) := st .test m v f [] t 0 0 0 0 0 0
def result (m f v : Word) := st .done m v f [] 0 0 0 0 0 0 0

def loadTime (a c b w : Nat) := (a+1) + ((c+1) + ((b+1) + (w+1)))

theorem load (m v : Word) (i a c b w : Nat) :
    let f := config a c b w
    Local.run prog (loadTime a c b w) (st .pre m v f [] 0 i i 0 0 0 0) =
      embed f.reverse i (Select.st .pre m [] a c i b w [] [] [] [] [] v) := by
  intro f
  unfold f config
  rw [loadTime,Local.add,pre,Nat.zero_add,Local.add,post,Nat.zero_add,
    Local.add,base,Nat.zero_add,width,Nat.zero_add]
  have h : config a c b w = putHeader a [] ++ (putHeader c [] ++
      (putHeader b [] ++ putHeader w [])) := by
    simp [config,← putHeader_append]
  unfold config at h
  rw [h]
  simp only [List.reverse_append,List.append_assoc,List.append_nil]
  rfl

theorem restore (m f v : Word) (i : Nat) :
    Local.run prog (1 + ((f.length+1) + (i+1)))
      (embed f.reverse i (Select.result m v)) = waiting m f v i := by
  rw [Local.add prog 1]
  change Local.run prog _ (st .rewind m v [] f.reverse 0 0 i 0 0 0 0) = _
  rw [Local.add,← List.length_reverse (as := f),rewind,List.reverse_reverse,
    List.append_nil,reset,Nat.zero_add]
  rfl

def params (p : Args) := config p.pre.length p.post.length p.base (indexWidth p.domain)

def price (p : Args) := 1 + ((p.index+1) +
  (loadTime p.pre.length p.post.length p.base (indexWidth p.domain) +
    (Select.steps p + (1 + (((params p).length+1) + (p.index+1))))))

theorem once (p : Args) (u v : Word) :
    Local.run prog (price p) (waiting (Select.src p u) (params p) v (p.index+1)) =
      waiting (Select.src p u) (params p) (Source.frame p ++ v) p.index := by
  rw [price,Local.add prog 1]
  change Local.run prog _ (st .rank (Select.src p u) v (params p) []
    p.index 0 0 0 0 0 0) = _
  rw [Local.add,rank,Nat.zero_add,Local.add,params,load]
  have h := Select.complete p u v
  unfold Select.boot at h
  rw [Local.add,Local.segment Select.prog prog _ (link _ _) h]
  exact restore _ _ _ _

variable {k : Nat} (d : Menus k) (a : Fin k) (b n : Nat)
def setup := config a.val (k-(a.val+1)) b (indexWidth n)

def time : Nat → Nat
  | 0 => 0
  | j+1 => price (Source.operands d a j b n) + time j

def instructions (t : Nat) :=
  (List.finRange t).flatMap fun i => Source.frame (Source.operands d a i.val b n)

theorem one (j : Nat) (u v : Word) :
    let m := Source.headers (radices d) ++ u
    Local.run prog (price (Source.operands d a j b n)) (waiting m (setup a b n) v (j+1)) =
      waiting m (setup a b n) (Source.frame (Source.operands d a j b n) ++ v) j := by
  have g := once (Source.operands d a j b n) u v
  rw [Select.src,Select.raw_eq] at g
  simp only [params,Source.operands,List.length_take,List.length_drop,Select.count,
    Nat.min_eq_left (Nat.le_of_lt a.isLt)] at g
  exact g

theorem actions (t : Nat) (u v : Word) :
    let m := Source.headers (radices d) ++ u
    Local.run prog (time d a b n t) (waiting m (setup a b n) v t) =
      waiting m (setup a b n) (instructions d a b n t ++ v) 0 := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    intro m
    unfold m
    rw [time,Local.add,one,ih]
    simp [instructions,List.finRange_succ_last,List.flatMap_map,
      List.append_assoc,Fin.last]

theorem complete (t : Nat) (u v : Word) :
    let m := Source.headers (radices d) ++ u
    let z := waiting m (setup a b n) v t
    Local.run prog (time d a b n t + 1) z = result m (setup a b n) (instructions d a b n t ++ v) ∧
    ∀ j, prog.final (Local.run prog j z).pc = true ↔ time d a b n t + 1 ≤ j := by
  intro m z
  apply Local.halt prog (y := waiting m (setup a b n) (instructions d a b n t ++ v) 0)
  · exact actions d a b n t u v
  · rfl
  · rfl
  · rfl

theorem physical (u v : Word) :
    let t := (d a).val
    let ticks := 2*(time d a b n t + 1)
    let m := Source.headers (radices d) ++ u
    let z := Local.install (waiting m (setup a b n) v t)
    Local.after prog ticks z =
      Local.install (result m (setup a b n) (instructions d a b n t ++ v)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ ticks ≤ j :=
  Local.physical prog (complete d a b n (d a).val u v)

theorem inline_eq (h : (d a).val ≠ 1) :
    Source.menu d b n a =
      Source.copy (putHeader (d a).val []) ++ instructions d a b n (d a).val := by
  rw [Source.menu,if_neg h]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Repeat
