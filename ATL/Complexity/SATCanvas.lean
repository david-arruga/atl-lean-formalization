import ATL.Complexity.SATChunk

/-! A sparse mask on a fixed product alphabet. Its logical width is
the sum of retained variant counts over the scanned interval. -/
namespace ATL.Complexity.SATCanvas
open Encoding SATStamp SATLayout SATReadRows SATMaskTrace DecisionLink

abbrev space := TrackProduct.size 16 size
abbrev Base := Tape size
abbrev Ink := Tape 16
def board (s : Base) (a : Ink) := TrackProduct.tape a s
def room (z : Letter) := (variants.filter (fun k =>
  SATPins.decode (TrackProduct.read 16 SATFlags.space (exchange z)).1 (index k))).length

theorem limit (z : Letter) : room z ≤ 4 := List.length_filter_le ..

def slots (s : Base) (i : Int) : Nat → Nat
  | 0 => 0
  | n+1 => room (s i) + slots s (i+1) n

def put (a : Ink) (i : Int) (z : Symbol 16) : Ink := fun j => if j = i then z else a j

def paint (s : Base) (i : Int) : Nat → Word → Ink → Ink
  | 0,_,a => a
  | n+1,w,a =>
    let k := room (s i)
    paint s (i+1) n (w.drop k) (put a i (SATChunk.pack (w.take k)))

theorem before (s : Base) (i : Int) (n : Nat) (w : Word) (a : Ink) (j : Int) (h : j < i) :
    paint s i n w a j = a j := by
  induction n generalizing i w a with
  | zero => rfl
  | succ n ih =>
    rw [paint,ih _ _ _ (by omega)]
    simp [put,show j ≠ i by omega]

theorem overwrite (s : Base) (i : Int) (n : Nat) (w : Word) (a : Ink)
    (j : Int) (h : j < i) (z y : Symbol 16) :
    put (paint s i n w (put a j z)) j y = paint s i n w (put a j y) := by
  induction n generalizing i w a with
  | zero => funext l; simp [paint,put]; split <;> simp_all
  | succ n ih =>
    have swap (u v : Symbol 16) : put (put a j u) i v = put (put a i v) j u := by
      funext l
      simp only [put]
      split <;> split <;> first | rfl | omega
    rw [paint,paint,swap,swap y]
    exact ih _ _ _ (by omega)

theorem clean (s : Base) (i : Int) (n : Nat) :
    paint s i n (zero (slots s i n)) SATLayout.clear = SATLayout.clear := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have blank : put SATLayout.clear i .blank = SATLayout.clear := by
      funext j; simp [put,SATLayout.clear]
    rw [slots,paint,zero,List.take_replicate,List.drop_replicate,
      Nat.min_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      ← zero,← zero,SATChunk.clear,blank]
    exact ih _

def readMask (s : Base) (a : Ink) (i : Int) : Nat → Word
  | 0 => []
  | n+1 => SATChunk.unpack (room (s i)) (a i) ++ readMask s a (i+1) n

theorem recover (s : Base) (i : Int) (n : Nat) (w : Word) (a : Ink)
    (h : w.length = slots s i n) : readMask s (paint s i n w a) i n = w := by
  induction n generalizing i w a with
  | zero => simp [slots] at h; rw [h]; rfl
  | succ n ih =>
    rw [slots] at h
    have le : room (s i) ≤ w.length := by omega
    have eq := SATChunk.inverse (w.take (room (s i))) (by
      rw [List.length_take,Nat.min_eq_left le]; exact limit _)
    rw [List.length_take,Nat.min_eq_left le] at eq
    rw [paint,readMask,before _ _ _ _ _ _ (by omega),put,if_pos rfl,eq,
      ih _ _ _ (by rw [List.length_drop]; omega),List.take_append_drop]

end ATL.Complexity.SATCanvas
