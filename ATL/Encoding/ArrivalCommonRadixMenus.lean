import ATL.Encoding.ArrivalCommonRadixInline

/-! Traverse players from right to left. The delimiter between the
two unary counts moves left by one after each noninitial player.
The base and width remain in the untouched end of the configuration. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun
open Stack Op Pipeline.Finite

inductive PC where
  | call (q : Inline.PC) | next | move | add | sep | restore | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.next,.move,.add,.sep,.restore,.done] ++ Cover.all.map PC.call,by
    intro q
    cases q with
    | call j => exact List.mem_append_right _ (unary_mem PC.call j)
    | _ => simp⟩

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .call .done,_ => (.next,idle)
  | .call q,h =>
    let z := Inline.rule q h
    (.call z.1,z.2)
  | .next,h =>
    if h.pending.getD false then (.move,{ idle with pending := pop })
    else (.done,idle)
  | .move,h =>
    if h.pending.getD false then (.move,{ idle with pending := pop, player := push true })
    else (.add,{ idle with pending := pop })
  | .add,_ => (.sep,{ idle with pending := push true })
  | .sep,_ => (.restore,{ idle with pending := push false })
  | .restore,h =>
    if h.player.isSome then (.restore,{ idle with player := pop, pending := push true })
    else (.call (.measure false .seek),idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (s : Local.State Inline.PC) : Local.State PC := ⟨.call s.pc,s.data⟩

theorem link (s : Local.State Inline.PC) (h : Inline.prog.final s.pc = false) :
    Local.step prog (embed s) = embed (Local.step Inline.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

def st (q : PC) (m f v : Word) (i : Nat) : Local.State PC :=
  ⟨q,{(Repeat.waiting m f v 0).data with player := unary i}⟩

variable (m f v : Word) (i j : Nat)

theorem move :
    Local.run prog (i+1) (st .move m (putHeader i f) v j) =
      st .add m f v (j+i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [show j+i.succ = j+1+i by omega]
    exact ih (j+1)

theorem restore :
    Local.run prog (i+1) (st .restore m (putHeader j f) v i) =
      embed (Inline.boot m (putHeader (j+i) f) v) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [show j+i.succ = j+1+i by omega]
    exact ih (j+1)

def shift (a : Nat) := 1 + ((a+1) + (2 + (a+1)))

theorem advance :
    Local.run prog (shift i) (st .next m (putHeader (i+1) f) v 0) =
      embed (Inline.boot m (putHeader i (true::f)) v) := by
  rw [shift,Local.add prog 1]
  change Local.run prog _ (st .move m (putHeader i f) v 0) = _
  rw [Local.add,move,Nat.zero_add,Local.add prog 2]
  have h := restore m (true::f) v i 0
  rw [Nat.zero_add] at h
  exact h

variable {k : Nat} (d : Menus k) (b n : Nat)
def boot (m : Word) (a : Fin k) (b n : Nat) (v : Word) :=
  embed (Inline.boot m (Repeat.setup a b n) v)

def toll (a : Fin k) :=
  Inline.steps d a b n + 1 + (if a.val = 0 then 0 else shift (a.val-1))

def cost (t : Nat) := (((List.finRange k).take t).map (toll d b n)).sum
def body (t : Nat) := ((List.finRange k).take t).flatMap (Source.menu d b n)

theorem call (a : Fin k) (u : Word) :
    let z := Source.headers (Setup.radices d) ++ u
    Local.run prog (Inline.steps d a b n + 1) (boot z a b n v) =
      st .next z (Repeat.setup a b n) (Source.menu d b n a ++ v) 0 := by
  intro z
  rw [boot,Local.add,Local.segment Inline.prog prog embed link (Inline.complete d a b n u v)]
  rfl

theorem prior (r : Nat) (h : r+1 < k) :
    Local.run prog (shift r) (st .next m (Repeat.setup (⟨r+1,h⟩ : Fin k) b n) v 0) =
      boot m (⟨r,by omega⟩ : Fin k) b n v := by
  unfold boot Repeat.setup Repeat.config
  dsimp only
  rw [show k-(r+1) = (k-(r+1+1))+1 by omega,advance]
  rfl

theorem split (r : Nat) (h : r < k) :
    (List.finRange k).take (r+1) = (List.finRange k).take r ++ [⟨r,h⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.getElem_finRange]
  rfl

theorem sweep (u : Word) (r : Nat) (h : r < k) :
    let z := Source.headers (Setup.radices d) ++ u
    Local.run prog (cost d b n (r+1)) (boot z ⟨r,h⟩ b n v) =
      st .next z (Repeat.setup (⟨0,by omega⟩ : Fin k) b n) (body d b n (r+1) ++ v) 0 := by
  intro z
  induction r generalizing v with
  | zero =>
    simp only [cost,body,split 0 h,List.take_zero,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      toll]
    exact call v d b n ⟨0,h⟩ u
  | succ r ih =>
    let a : Fin k := ⟨r+1,h⟩
    have e : cost d b n (r+1+1) =
        (Inline.steps d a b n + 1) + (shift r + cost d b n (r+1)) := by
      unfold cost
      rw [split _ h,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,toll,
        a,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      omega
    have w : body d b n (r+1+1) = body d b n (r+1) ++ Source.menu d b n a := by
      unfold body
      rw [split _ h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [e,w,List.append_assoc,Local.add,call,Local.add,prior]
    exact ih _ (by omega)

theorem physical (hk : 0 < k) (u : Word) :
    let z := Source.headers (Setup.radices d) ++ u
    let t := 2*(cost d b n k+1)
    let init := Local.install (boot z (⟨k-1,by omega⟩ : Fin k) b n v)
    let y := st .done z (Repeat.setup (⟨0,hk⟩ : Fin k) b n)
      ((List.finRange k).flatMap (Source.menu d b n) ++ v) 0
    Local.after prog t init = Local.install y ∧
    ∀ j, Local.stopped prog (Local.after prog j init).phase = true ↔ t ≤ j := by
  intro z t init y
  apply Local.physical
  apply Local.halt prog (y := st .next z (Repeat.setup (⟨0,hk⟩ : Fin k) b n)
    ((List.finRange k).flatMap (Source.menu d b n) ++ v) 0)
  · have g := sweep v d b n u (k-1) (by omega)
    rw [Nat.sub_add_cancel hk,body,List.take_of_length_le (by simp)] at g
    exact g
  · rfl
  · rfl
  · rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun
