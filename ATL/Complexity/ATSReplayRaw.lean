import ATL.Complexity.ATSOracleHistory

/-! A list decoder for the replay verifier. It keeps only the answers
before the first absent position. Presence bits after that position
need not be absent. Both masks must be present in full, even if the
first position is absent. No promise about the input is needed. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding

structure Packet where
  word : Word
  prior : Word
  cert : Word
  deriving DecidableEq, Repr

def project {s : Nat} (h : History s) : Packet :=
  ⟨h.word,(List.ofFn h.answers).take h.index.val,h.cert⟩

def slice (k : Nat) (u : Word) : Option (Word × Word) :=
  if k ≤ u.length then some (u.take k,u.drop k) else none

def masks (s : Nat) (w u : Word) : Option Packet := do
  let p := (w.length+2)^s
  let (m,t) ← slice p u
  let (a,z) ← slice p t
  let i := m.findIdx Bool.not
  if i < p then some ⟨w,a.take i,z⟩ else none

def read (s : Nat) (u : Word) : Option Packet := do
  let (n,v) ← readHeader u
  let (w,t) ← slice n v
  masks s w t

theorem slice_eq (k : Nat) (u : Word) :
    slice k u = (readMask k u).map fun (m,t) => (m.toList,t) := by
  by_cases h : k ≤ u.length
  · simp [slice,readMask,h]
  · simp [slice,readMask,h]; omega

private theorem mapped (s : Nat) (w u : Word) :
    masks s w u = Option.map (@project s) (do
      let p := (w.length+2)^s
      let (mask,t) ← readMask p u
      let (a,z) ← readMask p t
      let i := mask.toList.findIdx Bool.not
      if h : i < p then some ⟨w,fun j => a[j.val],⟨i,h⟩,z⟩ else none) := by
  simp only [masks,slice_eq,bind]
  cases readMask ((w.length+2)^s) u with
  | none => rfl
  | some x =>
    obtain ⟨m,t⟩ := x
    simp only [Option.map_some,Option.bind_some]
    cases readMask ((w.length+2)^s) t with
    | none => rfl
    | some x =>
      obtain ⟨a,z⟩ := x
      by_cases e : m.toList.findIdx Bool.not < (w.length+2)^s
      · simp only [Option.map_some,Option.bind_some,if_pos e,dif_pos e,project,
          ← Vector.toList_ofFn,Vector.ofFn_getElem]
      · simp only [Option.map_some,Option.bind_some,if_neg e,dif_neg e,Option.map_none]

theorem read_eq (s : Nat) (u : Word) :
    read s u = (decode s u).map project := by
  simp only [read,decode,bind]
  cases readHeader u with
  | none => rfl
  | some x =>
    obtain ⟨n,v⟩ := x
    by_cases h : n ≤ v.length
    · simp only [Option.bind_some,slice,if_pos h]
      exact mapped s _ _
    · simp only [Option.bind_some,slice,if_neg h,Option.bind_none]
      refine Eq.trans ?_ (mapped s (v.take n) (v.drop n))
      have l : 0 < ((v.take n).length+2)^s := Nat.pow_pos (by omega)
      have e : slice (((v.take n).length+2)^s) (v.drop n) = none := by
        simp only [slice,List.length_drop]
        rw [if_neg (by omega)]
      simp only [masks,e,bind,Option.bind_none]

theorem slice_ok {n : Nat} {u w t : Word} (h : slice n u = some (w,t)) :
    w.length = n ∧ w ++ t = u := by
  unfold slice at h
  split at h
  · cases h; simp [*]
  · contradiction

/-- Exact accounting, including the header delimiter, both complete
masks and every unused bit of the certificate. -/
theorem fits {s : Nat} {u : Word} {x : Packet} (h : read s u = some x) :
    2*x.word.length+1+2*(x.word.length+2)^s+x.cert.length = u.length ∧
    x.prior.length < (x.word.length+2)^s := by
  simp only [read,masks,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨n,v⟩,hn,⟨w,t⟩,hw,⟨m,y⟩,hm,⟨a,z⟩,ha,hx⟩ := h
  dsimp only at hw hm ha hx
  split at hx
  · cases hx
    obtain ⟨wl,wt⟩ := slice_ok hw
    obtain ⟨ml,my⟩ := slice_ok hm
    obtain ⟨al,az⟩ := slice_ok ha
    rw [(readHeader_iff ..).mp hn,putHeader_length,← wt,← my,← az]
    simp only [List.length_append,List.length_take]
    omega
  · contradiction

end ATL.Complexity.ATSOracleTape.Raw
