import ATL.Encoding.ArrivalStackRule

/-! Represent every live counter by an explicit stack of true bits.
A rejected internal frame leaves its scratch unspecified. The final
observation ignores a pending count on incomplete menu inputs. -/
namespace ATL.Encoding.Listed.Forward.Stack

def unary : Nat → Word
  | 0 => []
  | n+1 => true :: unary n

theorem unary_length (n : Nat) : (unary n).length = n := by
  induction n <;> simp_all [unary]

def base (s : Word) (n : Nat) (c : Word) (w a i : Nat) (o : Word) : Bank Word :=
  { menu := s, left := [], right := c, width := unary w, spent := [],
    player := unary a, usedPlayer := [], action := unary i, usedAction := [],
    size := [], pending := unary n, bits := [], dst := [], hits := [], out := o }

def working (s : Word) (n : Nat) (o l r : Word) (q : Head.Query)
    (w z t : Nat) (y : Head.Sink) : Bank Word :=
  { base s n r w q.player q.action o with
    left := l, usedPlayer := unary q.usedPlayer, usedAction := unary q.usedAction,
    size := unary z, spent := unary t, bits := y.bits, hits := unary y.hits }

def inner (s : Word) (n : Nat) (o : Word) : Head.State → Config
  | .header l r q w z y => ⟨⟨.header,none⟩,working s n o l r q w z 0 y⟩
  | .body l r q w z y => ⟨⟨.body,q.result⟩,working s n o l r q w z 0 y⟩
  | .tag l r q w t y => ⟨⟨.tag,q.result⟩,working s n o l r q w 0 t y⟩
  | .reset l r q w t y => ⟨⟨.reset,none⟩,working s n o l r q w 0 t y⟩
  | .rewind l r q w y => ⟨⟨.rewind,none⟩,working s n o l r q w 0 0 y⟩
  | .done r q w y => ⟨⟨.finish,none⟩,working s n o [] r q w 0 0 y⟩
  | .fault => ⟨⟨.fault,none⟩,uniform []⟩

def job (j : MenuControl.Job) (o : Word) :=
  base j.input j.pending j.cache j.width j.player j.action o

def pack : MenuControl.State → Config
  | .readMenu s c w a n o => ⟨⟨.load,none⟩,base s n c w a 0 o⟩
  | .ask j o => ⟨⟨.ask,none⟩,job j o⟩
  | .invoke s n x o => inner s n o x
  | .turn j n r d o => ⟨⟨.turn,none⟩,{ job j o with hits := unary n, bits := r, dst := d }⟩
  | .hitCount j n d o => ⟨⟨.count,none⟩,{ job j o with hits := unary n, dst := d }⟩
  | .putTags j d o => ⟨⟨.send,none⟩,{ job j o with dst := d }⟩
  | .done c w a o => ⟨⟨.done,none⟩,base [] 0 c w a 0 o⟩

def clean (q : Head.Query) : Prop :=
  q.usedPlayer = 0 ∧ q.usedAction = 0 ∧ q.result = none

def ready : Head.State → Prop
  | .header _ _ q .. | .rewind _ _ q .. | .done _ q .. => clean q
  | _ => True

def sim (x : MenuControl.State) (m : Config) : Prop :=
  match x with
  | .invoke _ _ .fault _ => m.cpu.mode = .fault
  | .invoke _ _ h _ => m = pack x ∧ ready h
  | .done c w a o => ∃ n, m = ⟨⟨.done,none⟩,base [] n c w a 0 o⟩
  | _ => m = pack x

end ATL.Encoding.Listed.Forward.Stack
