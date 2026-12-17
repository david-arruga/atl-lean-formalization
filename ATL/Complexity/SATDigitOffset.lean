import ATL.Complexity.SATDigitLayout

/-! Extend a dense address by the slot count or by the current
rank. The repeat counters restore themselves on overflow. -/
namespace ATL.Complexity.SATDigitOffset
open SATProfileStrip SATProfileRepeat SATDigitLayout DecisionLink TrackProduct
def cost (l k : Nat) := clock k (2*(l+k)+3)
def extend (byCount : Bool) : Σ q, Machine q E :=
  if byCount then ⟨_,wrapJ extendM⟩ else ⟨_,extendJ⟩

theorem append (s : Strip) (ok : Symbol.blank ∉ s) (k l : Nat) (lt : l < k) :
    ∃ t ≤ 2*(s.length+k)+3, Call (SATProfileAppend.machine (.input false)) 0
      (SATProfileAppend.ready (s ++ bits false l)) t true 0
      (SATProfileAppend.ready (s ++ bits false (l+1))) := by
  have p := SATProfileAppend.call (.input false) (s ++ bits false l)
    (by simp [ok,bits,List.mem_replicate])
  rw [List.append_assoc,show bits false l ++ [.input false] = bits false (l+1)
    by rw [bits,bits,List.replicate_succ']] at p
  exact ⟨_,by simp only [List.length_append,bits,List.length_replicate]; omega,p⟩

variable (w a m j : Nat) (s : Strip) (ok : Symbol.blank ∉ s)
include ok

theorem count :
    ∃ t ≤ cost s.length m, Call (wrapJ extendM) 0 (args w a m j s) t true 0
      (args w a m j (s ++ bits false m)) := by
  let f := fun l => base w a (s ++ bits false l)
  have h : Steps (a := SATProfileBuild.alphabet)
      (wrapM (wrapA (SATProfileField.push (.input false)))) f m (2*(s.length+m)+3) := by
    intro l lt i
    obtain ⟨_,ht,p⟩ := append s ok m l lt
    exact ⟨_,ht,TrackProduct.call alongM (arg m i) (TrackProduct.call SATProfileBuild.view
      (arg a 0) (TrackProduct.call SATProfileField.view (arg w 0) p))⟩
  obtain ⟨_,ht,p⟩ := SATProfileRepeat.call _ _ _ _ h
  have eq : f 0 = base w a s := by simp [f,bits]
  rw [eq] at p
  exact ⟨_,ht,TrackProduct.call alongJ (arg j 0) p⟩

theorem rank :
    ∃ t ≤ cost s.length j, Call extendJ 0 (args w a m j s) t true 0
      (args w a m j (s ++ bits false j)) := by
  let f := fun l => middle w a m (s ++ bits false l)
  have h : Steps (a := D) (scratch (SATProfileAppend.machine (.input false))) f j
      (2*(s.length+j)+3) := by
    intro l lt i
    obtain ⟨_,ht,p⟩ := append s ok j l lt
    exact ⟨_,ht,TrackProduct.call alongJ (arg j i) (TrackProduct.call alongM (arg m 0)
      (TrackProduct.call SATProfileBuild.view (arg a 0)
        (TrackProduct.call SATProfileField.view (arg w 0) p)))⟩
  obtain ⟨_,ht,p⟩ := SATProfileRepeat.call _ _ _ _ h
  have eq : f 0 = middle w a m s := by simp [f,bits]
  rw [eq] at p
  exact ⟨_,ht,p⟩

theorem call (byCount : Bool) :
    let k := if byCount then m else j
    ∃ t ≤ cost s.length k, Call (extend byCount).2 0 (args w a m j s) t true 0
      (args w a m j (s ++ bits false k)) := by
  cases byCount
  · exact rank w a m j s ok
  · exact count w a m j s ok

end ATL.Complexity.SATDigitOffset
