import ATL.Encoding.ArrivalCommonRadixPrefix

/-! Paid conversion between separate unary parameters and the reusable
sweep configuration, in both directions. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun
open Stack

def st (q : PC) (m l v f : Word) (p k b w : Nat) : Local.State PC :=
  ⟨q,{ (Select.st .pre m [] 0 k 0 b w f [] [] [] [] v).data with
    usedAction := l, usedPlayer := unary p }⟩

def boot (m : Word) (p k b n : Nat) (v : Word) :=
  st .read m [] v [] p k b (indexWidth n)

variable (m l v f : Word) (k b w i : Nat)

theorem read (r : Word) :
    Local.run prog (r.length+1) (st .read (r ++ m) l v [] r.length k b w) =
      st .width m (false :: (r.reverse ++ l)) v [false] 0 k b w := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact ih (a::l)

theorem width :
    Local.run prog (w+1) (st .width m l v (putHeader i []) 0 k b w) =
      st .base m l v (false :: putHeader (i+w) []) 0 k b 0 := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [show i+w.succ = i+1+w by omega]
    exact ih (i+1)

theorem base :
    Local.run prog (b+1) (st .base m l v (putHeader i f) 0 (k+1) b 0) =
      st .sep m l v (false :: putHeader (i+b) f) 0 k 0 0 := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    rw [show i+b.succ = i+1+b by omega]
    exact ih (i+1)

theorem count :
    Local.run prog (k+1) (st .count m (false::l) v (putHeader i f) 0 k 0 0) =
      wrap l (MenusRun.embed (Inline.boot m (putHeader (i+k) f) v)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i+1+k by omega]
    exact ih (i+1)

def loadTime (p k b w : Nat) := (p+1) + ((w+1) + ((b+1) + (1+k)))

theorem pack (r : Word) (n : Nat) (hk : 0 < k) :
    Local.run prog (loadTime r.length k b (indexWidth n))
      (boot (r ++ m) r.length k b n v) =
      wrap r.reverse (MenusRun.boot m (⟨k-1,by omega⟩ : Fin k) b n v) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [boot,loadTime,Local.add,read,List.append_nil,Local.add]
    have a := width m (false::r.reverse) v (k+1) b (indexWidth n) 0
    have c := base m (false::r.reverse) v (putHeader (indexWidth n) []) k b 0
    have e := count m r.reverse v (false :: putHeader b (putHeader (indexWidth n) [])) k 0
    rw [Nat.zero_add] at a c e
    rw [show [false] = putHeader 0 [] from rfl,a,Local.add]
    change Local.run prog (1+(k+1)) (Local.run prog (b+1)
      (st .base m (false::r.reverse) v (putHeader 0 (putHeader (indexWidth n) [])) 0 (k+1) b 0)) = _
    rw [c,Local.add prog 1]
    simp only [MenusRun.boot,Repeat.setup,Repeat.config,Nat.add_sub_cancel,Nat.sub_self]
    exact e

theorem players :
    Local.run prog (k+1) (st .players m l v (putHeader k f) 0 i 0 0) =
      st .getBase m l v f 0 (i+k) 0 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i+1+k by omega]
    exact ih (i+1)

theorem getBase :
    Local.run prog (b+1) (st .getBase m l v (putHeader b f) 0 k i 0) =
      st .getWidth m l v f 0 k (i+b) 0 := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    rw [show i+b.succ = i+1+b by omega]
    exact ih (i+1)

theorem getWidth :
    Local.run prog (w+1) (st .getWidth m l v (putHeader w []) 0 k b i) =
      last (Labels.embed l (Seek.st .look m [] 0 k b (i+w) v)) := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [show i+w.succ = i+1+w by omega]
    exact ih (i+1)

def unloadTime (k b w : Nat) := 1 + (k + ((b+1) + (w+1)))

theorem unpack (n : Nat) (hk : 0 < k) :
    Local.run prog (unloadTime k b (indexWidth n))
      (wrap l (MenusRun.st .done m (Repeat.setup (⟨0,hk⟩ : Fin k) b n) v 0)) =
      last (Labels.embed l (Seek.boot m k b n v)) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [unloadTime,Local.add prog 1]
    change Local.run prog _
      (st .players m l v (putHeader k (putHeader b (putHeader (indexWidth n) []))) 0 1 0 0) = _
    rw [Local.add,players,Nat.add_comm 1 k,Local.add,getBase,Nat.zero_add,getWidth,Nat.zero_add]
    rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun
