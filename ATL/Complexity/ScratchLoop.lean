import ATL.Complexity.ScratchBlock
import ATL.Complexity.ClaimCounters

/-! Allocate one fixed zero block per length digit after initial padding. -/
namespace ATL.Complexity.ScratchLoop
open Transducer BinaryCounter ScratchBlock LengthRegister LengthNavigation

variable (c : Nat)
abbrev size (c : Nat) := 8+(c+4)
private abbrev four (c : Nat) : Fin (size c) := ⟨4,by unfold size; omega⟩
private abbrev five (c : Nat) : Fin (size c) := ⟨5,by unfold size; omega⟩
private abbrev six (c : Nat) : Fin (size c) := ⟨6,by unfold size; omega⟩

def tag (b : Bool) : Symbol 1 := if b then .work 0 else .blank

def label (q : Fin (c+4)) : Fin (size c) :=
  if (writer c).halt q then four c else rightLabel 8 q

/-- On the outward pass the current digit becomes a tag. The return
skips the length delimiter before interpreting either tag. -/
def cmd (q : Fin (size c)) (s : Symbol 1) : Command (size c) 1 :=
  if q.val = 0 then ⟨1,.stay,s,.left,none⟩
  else if q.val = 1 then
    match s with
    | .work _ => ⟨2,.stay,s,.right,none⟩
    | _ => ⟨1,.stay,s,.left,none⟩
  else if q.val = 2 then
    match s with
    | .input b => ⟨3,.stay,tag b,.right,none⟩
    | _ => ⟨⟨7,by unfold size; omega⟩,.stay,s,.right,none⟩
  else if q.val = 3 then
    match s with
    | .work _ => ⟨label c 0,.stay,s,.stay,none⟩
    | _ => ⟨3,.stay,s,.right,none⟩
  else if q.val = 4 then ⟨five c,.stay,s,.left,none⟩
  else if q.val = 5 then ⟨six c,.stay,s,.left,none⟩
  else
    match s with
    | .input _ => ⟨six c,.stay,s,.left,none⟩
    | .blank => ⟨2,.stay,.input false,.right,none⟩
    | .work _ => ⟨2,.stay,.input true,.right,none⟩

def loop : Transducer (size c) 1 where
  start := 0
  halt q := q.val == 7
  transition q b s :=
    if h : q.val < 8 then cmd c q s
    else retarget (label c) ((writer c).transition ⟨q.val-8,by have hq : q.val < 8+(c+4) := q.isLt; omega⟩ b s)

theorem embed : (loop c).Simulates (writer c) (label c) := by
  intro v z live
  have h : ¬ 8+z.control.val < 8 := by omega
  have e : 8+z.control.val ≠ 7 := by omega
  have lab : label c z.control = rightLabel 8 z.control := by simp [label,live]
  simp only [tick,relabel,loop,lab,rightLabel,dif_neg h,Nat.add_sub_cancel_left,
    live,Bool.false_eq_true,if_false,retarget,beq_iff_eq,e]

variable {w : List Bool} (i : Position w)

def pt (q : Fin (size c)) (j : Nat) (t : Tape) : Internal (size c) 1 w := ⟨q,i,j,t⟩

private theorem instruction (q : Fin (size c)) (j : Nat) (t : Tape) (s : Symbol 1)
    (h : q.val < 7) (e : t j = s) :
    (loop c).tick (pt c i q j t) =
      let a := cmd c q s
      (pt c i a.target (move j a.workMove) (put t j a.write),none) := by
  simp only [tick,pt,loop,beq_iff_eq,show q.val ≠ 7 by omega,if_false,
    dif_pos (show q.val < 8 by omega),e]
  simp only [cmd]
  split
  · rfl
  split
  · cases s <;> rfl
  split
  · cases s <;> rfl
  split
  · cases s <;> rfl
  split
  · rfl
  split
  · rfl
  cases s <;> rfl

private theorem keep (t : Tape) (j : Nat) (s : Symbol 1) (e : t j = s) :
    put t j s = t := by
  funext k
  by_cases h : k = j <;> simp [put,h,e]

private theorem readStep (q : Fin (size c)) (j : Nat) (t : Tape) (s : Symbol 1)
    (h : q.val < 7) (e : t j = s) (same : (cmd c q s).write = s) :
    (loop c).tick (pt c i q j t) =
      (pt c i (cmd c q s).target (move j (cmd c q s).workMove) t,none) := by
  rw [instruction c i q j t s h e]
  simp only [same,keep _ _ _ e]

private theorem digit (bs : List Bool) (t : Tape) (p j : Nat)
    (h : j < bs.length) : ∃ b, body p bs t (p+j) = .input b := by
  induction bs generalizing p j t with
  | nil => simp at h
  | cons b bs ih =>
    rw [body]
    cases j with
    | zero =>
      change ∃ x, body (p+1) bs (put t p (.input b)) p = .input x
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      exact ⟨b,by simp [put]⟩
    | succ j =>
      rw [show p+j.succ = p+1+j by omega]
      exact ih _ _ _ (by simpa using h)

private theorem endCell (bs : List Bool) (t : Tape) (p : Nat) :
    body p bs t (p+bs.length) = .blank := by
  induction bs generalizing p t with
  | nil => simp [body,put]
  | cons b bs ih =>
    rw [body,List.length_cons,show p+(bs.length+1) = p+1+bs.length by omega,ih]

private theorem under (bs : List Bool) (t : Tape) (p j : Nat) (s : Symbol 1) (h : j < p) :
    body p bs (put t j s) = put (body p bs t) j s := by
  have comm (a : Symbol 1) : put (put t j s) p a = put (put t p a) j s := by
    funext x
    by_cases e : x = j
    · subst x; simp [put,Nat.ne_of_lt h]
    simp [put,e]
  induction bs generalizing t p with
  | nil => exact comm _
  | cons b bs ih =>
    rw [body,body,comm]
    apply ih <;> try omega
    intro a
    funext x
    by_cases e : x = j
    · subst x; simp [put,show j ≠ p+1 by omega]
    simp [put,e]


variable (bs : List Bool)
local notation "D" => bs.length
local notation "P" => (bs.length+2)

private theorem dataAt (k j : Nat) (h : 1 ≤ j) (l : j ≤ D) :
    ∃ b, area bs k j = .input b := by
  rw [preserve _ _ _ (by omega)]
  unfold source layout
  have e := digit bs (put blank 0 (.work 0)) 1 (j-1) (by omega)
  rw [show 1+(j-1) = j by omega] at e
  exact e

private theorem delim (k : Nat) : area bs k (D+1) = .blank := by
  rw [preserve _ _ _ (by omega)]
  unfold source layout
  rw [show D+1 = 0+1+D by omega,endCell]

private theorem mark (p : Nat) (xs : List Bool) (t : Tape) :
    layout p xs t p = .work 0 := by
  unfold layout
  rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]

private theorem tagged (k j : Nat) (b : Bool) (h : j < P) :
    layout P (List.replicate k false) (put (source bs) j (tag b)) =
    put (area bs k) j (tag b) := by
  unfold area layout
  have eq : put (put (source bs) j (tag b)) P (.work 0) =
      put (put (source bs) P (.work 0)) j (tag b) := by
    funext x
    by_cases e : x = j
    · subst x; simp [put,Nat.ne_of_lt h]
    simp [put,e]
  rw [eq,under _ _ _ _ _ (by omega)]

private theorem block (k j : Nat) (b : Bool) (h : j < P) :
    Silent (loop c) 0 (P+(k+c)+1)
      (pt c i (label c 0) P (put (area bs k) j (tag b)))
      (pt c i (four c) P (put (area bs (k+c)) j (tag b))) := by
  have g := append_block i c P (List.replicate k false) (put (source bs) j (tag b))
    (by
      intro x hx
      rw [put,if_neg (by omega)]
      exact tail_blank _ _ (by omega))
  have rep (n : Nat) : List.replicate n false ++ List.replicate c false = List.replicate (n+c) false := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.cons_append,ih,List.replicate_succ]
  rw [List.length_replicate,rep,tagged _ _ _ _ h,tagged _ _ _ _ h] at g
  have a := g.transfer (embed c) (by
    intro e
    have eq := congrArg (fun x => x.control.val) e
    change 0 = 2 at eq
    contradiction)
  exact a.widen (Nat.zero_le _) (by omega)

private theorem outward (k j : Nat) (b : Bool) (l : j ≤ D) (x : Nat)
    (h : j < x) (r : x ≤ D+1) :
    let t := put (area bs k) j (tag b)
    Silent (loop c) 0 (P+(k+c)+1) (pt c i 3 x t) (pt c i (label c 0) P t) := by
  let t := put (area bs k) j (tag b)
  have m : t P = .work 0 := by
    unfold t
    rw [put,if_neg (by omega)]
    exact mark _ _ _
  have stop : Silent (loop c) 0 (P+(k+c)+1) (pt c i 3 P t) (pt c i (label c 0) P t) :=
    .step (Nat.zero_le _) (show P ≤ P+(k+c)+1 by omega) (Nat.zero_le _)
      (show P ≤ P+(k+c)+1 by omega) (by rw [readStep c i _ _ _ _ (by exact (by decide : 3 < 7)) m rfl]; rfl)
  generalize eq : D+1-x = n
  induction n generalizing x with
  | zero =>
    have ex : x = D+1 := by omega
    subst x
    have e : t (D+1) = .blank := by simp [t,put,show D+1 ≠ j by omega,delim]
    refine Silent.trans ?_ stop
    exact .step (Nat.zero_le _) (show D+1 ≤ P+(k+c)+1 by omega) (Nat.zero_le _)
      (show P ≤ P+(k+c)+1 by omega) (by rw [readStep c i _ _ _ _ (by exact (by decide : 3 < 7)) e rfl]; rfl)
  | succ n ih =>
    obtain ⟨v,hv⟩ := dataAt bs k x (by omega) (by omega)
    have e : t x = .input v := by simp [t,put,show x ≠ j by omega,hv]
    refine Silent.trans ?_ (ih (x+1) (by omega) (by omega) (by omega))
    exact .step (Nat.zero_le _) (show x ≤ P+(k+c)+1 by omega) (Nat.zero_le _)
      (show x+1 ≤ P+(k+c)+1 by omega) (by rw [readStep c i _ _ _ _ (by exact (by decide : 3 < 7)) e rfl]; rfl)


private theorem rewind (q : Fin (size c)) (j x : Nat) (t : Tape) (hi : Nat) (r : x ≤ hi)
    (mode : q = 1 ∨ q = six c) (l : j ≤ x)
    (digits : ∀ y, j < y → y ≤ x → ∃ b, t y = .input b)
    (u : Tape)
    (base : (loop c).tick (pt c i q j t) =
      (pt c i 2 (j+1) u,none)) (bound : j+1 ≤ hi) :
    Silent (loop c) 0 hi (pt c i q x t)
      (pt c i 2 (j+1) u) := by
  induction x with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) bound base
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      exact .step (Nat.zero_le _) r (Nat.zero_le _) bound base
    obtain ⟨v,hv⟩ := digits (n+1) (by omega) (by omega)
    have mid : Silent (loop c) 0 hi (pt c i q n t)
        (pt c i 2 (j+1) u) := by
      exact ih (by omega) (by omega) (fun x a b => digits x a (by omega))
    refine Silent.trans ?_ mid
    refine .step (Nat.zero_le _) r (Nat.zero_le _) (show n ≤ hi by omega) ?_
    rcases mode with rfl | rfl <;>
      rw [readStep c i _ _ _ _ (by first | exact (by decide : 1 < 7) | exact (by decide : 6 < 7)) hv rfl] <;> rfl


theorem shuttle (k j : Nat) (l : 1 ≤ j) (r : j ≤ D) :
    Silent (loop c) 0 (P+(k+c)+1) (pt c i 2 j (area bs k))
      (pt c i 2 (j+1) (area bs (k+c))) := by
  obtain ⟨b,hb⟩ := dataAt bs k j l r
  let hi := P+(k+c)+1
  let u := area bs (k+c)
  let t := put u j (tag b)
  have a : Silent (loop c) 0 hi (pt c i 2 j (area bs k))
      (pt c i 3 (j+1) (put (area bs k) j (tag b))) :=
    .step (Nat.zero_le _) (show j ≤ hi by unfold hi; omega) (Nat.zero_le _)
      (show j+1 ≤ hi by unfold hi; omega)
      (by rw [instruction c i _ _ _ _ (by exact (by decide : 2 < 7)) hb]; rfl)
  have g := (a.trans (outward c i bs k j b r (j+1) (Nat.lt_succ_self _) (by omega))).trans
    (block c i bs k j b (by omega))
  have leave : Silent (loop c) 0 hi (pt c i (four c) P t) (pt c i (five c) (D+1) t) :=
    .step (Nat.zero_le _) (show P ≤ hi by unfold hi; omega) (Nat.zero_le _)
      (show D+1 ≤ hi by unfold hi; omega)
      (by rw [readStep c i _ _ _ _ (by exact (by decide : 4 < 7)) rfl rfl]; rfl)
  have skip : Silent (loop c) 0 hi (pt c i (five c) (D+1) t) (pt c i (six c) D t) :=
    .step (Nat.zero_le _) (show D+1 ≤ hi by unfold hi; omega) (Nat.zero_le _)
      (show D ≤ hi by unfold hi; omega)
      (by rw [readStep c i _ _ _ _ (by exact (by decide : 5 < 7)) rfl rfl]; rfl)
  apply ((g.trans leave).trans skip).trans
  refine rewind c i (six c) j D t hi (by unfold hi; omega) (.inr rfl) r ?_ u ?_
    (by unfold hi; omega)
  · intro x hx xd
    unfold t u
    rw [put,if_neg (by omega)]
    exact dataAt _ _ _ (by omega) xd
  · have e : t j = tag b := by simp [t,put]
    have orig : u j = .input b := by
      unfold u
      rw [preserve _ _ _ (by omega)]
      rw [preserve _ _ _ (by omega)] at hb
      exact hb
    have restore : put t j (.input b) = u := by
      funext x
      by_cases h : x = j <;> simp [put,t,h,orig]
    rw [instruction c i _ _ _ _ (by exact (by decide : 6 < 7)) e]
    cases b <;> exact congrArg (fun tape => (pt c i 2 (j+1) tape,none)) restore

private theorem beginScan :
    Silent (loop c) 0 (P+c+1) (pt c i 0 P (area bs c)) (pt c i 2 1 (area bs c)) := by
  have a : Silent (loop c) 0 (P+c+1) (pt c i 0 P (area bs c))
      (pt c i 1 (D+1) (area bs c)) :=
    .step (Nat.zero_le _) (show P ≤ P+c+1 by omega) (Nat.zero_le _)
      (show D+1 ≤ P+c+1 by omega)
      (by rw [readStep c i _ _ _ _ (by exact (by decide : 0 < 7)) rfl rfl]; rfl)
  have b : Silent (loop c) 0 (P+c+1) (pt c i 1 (D+1) (area bs c))
      (pt c i 1 D (area bs c)) :=
    .step (Nat.zero_le _) (show D+1 ≤ P+c+1 by omega) (Nat.zero_le _)
      (show D ≤ P+c+1 by omega)
      (by rw [readStep c i _ _ _ _ (by exact (by decide : 1 < 7)) (delim bs c) rfl]; rfl)
  apply (a.trans b).trans
  refine rewind c i 1 0 D _ _ (by omega) (.inl rfl) (by omega)
    (fun x hx xd => dataAt _ _ x hx xd) _ ?_ (by omega)
  have e : area bs c 0 = .work 0 := by
    rw [preserve _ _ _ (by omega)]
    exact mark _ _ _
  rw [readStep c i _ _ _ _ (by exact (by decide : 1 < 7)) e rfl]
  rfl


/-- Each restored digit accounts for one further block. -/
theorem after_digits (j : Nat) (h : j ≤ D) :
    Silent (loop c) 0 (P+c*(j+1)+1) (pt c i 0 P (area bs c))
      (pt c i 2 (j+1) (area bs (c*(j+1)))) := by
  induction j with
  | zero => simpa using beginScan c i bs
  | succ j ih =>
    rw [Nat.mul_succ c (j+1)]
    exact ((ih (by omega)).widen (Nat.le_refl _) (by omega)).trans
      (shuttle c i bs (c*(j+1)) (j+1) (by omega) h)

private abbrev stop (c : Nat) : Fin (size c) := ⟨7,by unfold size; omega⟩

theorem allocation :
    Silent (loop c) 0 (P+c*(D+1)+1) (pt c i 0 P (area bs c))
      (pt c i (stop c) P (area bs (c*(D+1)))) := by
  apply (after_digits c i bs D (Nat.le_refl _)).trans
  refine .step (Nat.zero_le _) (show D+1 ≤ P+c*(D+1)+1 by omega)
    (Nat.zero_le _) (show P ≤ P+c*(D+1)+1 by omega) ?_
  rw [readStep c i _ _ _ _ (by exact (by decide : 2 < 7)) (delim bs _) rfl]
  rfl

abbrev allocator := (padding c).chain (loop c)

def finalConfig (w : List Bool) : Internal ((13+(3+(c+4)))+size c) 1 w :=
  relabel (rightLabel (13+(3+(c+4))))
    (pt c (cursor w w.length (Nat.le_refl _)) (stop c) (boundary w)
      (area (bits w.length) (c*((bits w.length).length+1))))

theorem run_allocator (w : List Bool) :
    ∃ t, (allocator c).FirstHalt w t ∧ (allocator c).run w t = finalConfig c w ∧
      (allocator c).output w t = [] ∧
      (allocator c).space w t ≤ (bits w.length).length + c*((bits w.length).length+1) + 4 := by
  obtain ⟨u,h,e,o,b⟩ := padding_run c w
  obtain ⟨s,le,hs⟩ := earliest u h
  obtain ⟨eq,oe⟩ := (padding c).frozen hs.1 le
  obtain ⟨es,os,sz⟩ := Simulates.prefix (chain_left (padding c) (loop c)) rfl hs s (Nat.le_refl _)
  have entry : (allocator c).run w s =
      relabel (rightLabel (13+(3+(c+4))))
        (pt c (cursor w w.length (Nat.le_refl _)) 0 (boundary w) (area (bits w.length) c)) := by
    rw [es]
    unfold relabel leftLabel
    have live := hs.1
    unfold Halted at live
    rw [if_pos live,← eq,e]
    rfl
  have a := allocation c (cursor w w.length (Nat.le_refl _)) (bits w.length)
  have z := a.transfer (chain_right (padding c) (loop c)) (by
    intro he
    have hv := congrArg (fun x => x.control.val) he
    change 0 = 7 at hv
    contradiction)
  obtain ⟨v,_,last,out,bd⟩ := z.realize (t := s) entry
  have halt : (allocator c).Halted w v := by
    unfold Halted allocator
    rw [last]
    simp [chain,relabel,rightLabel,pt,loop,stop]
  obtain ⟨t,lt,ht⟩ := earliest v halt
  obtain ⟨et,ot⟩ := (allocator c).frozen ht.1 lt
  refine ⟨t,ht,et.symm.trans last,ot.symm.trans (out.trans (os.trans (oe.symm.trans o))),?_⟩
  have left := (padding c).space_mono (w := w) le
  have right := (allocator c).space_mono (w := w) lt
  have cap := Nat.mul_le_mul_left c (show 1 ≤ (bits w.length).length+1 by omega)
  rw [Nat.mul_one] at cap
  unfold boundary at b
  unfold allocator at *
  omega


/-- Choose one multiplier for all words. The allocated register can hold
the numerical stream ceiling. This does not execute the stream. -/
theorem stream_register (n a k : Nat) :
    ∃ b : Nat, ∀ w : List Bool, ∃ t,
      (allocator b).FirstHalt w t ∧
      (allocator b).run w t = finalConfig b w ∧
      (allocator b).output w t = [] ∧
      ClaimGame.Stream.ceiling n a (ClaimGame.Stream.deadline k w.length) <
        2^(b*((bits w.length).length+1)) ∧
      (allocator b).space w t ≤ (3*b+6)*(w.length+2).log2 := by
  obtain ⟨b,h⟩ := ClaimGame.Stream.measured_capacity n a k
  refine ⟨b,fun w => ?_⟩
  obtain ⟨t,halt,last,out,bound⟩ := run_allocator b w
  obtain ⟨cap,sz⟩ := h w.length
  refine ⟨t,halt,last,out,cap,?_⟩
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have := width_bound w.length
  rw [Nat.add_mul]
  omega

end ATL.Complexity.ScratchLoop
