import ATL.Encoding.ArrivalCommonPayload

/-! Inspect a positive menu in place. The outer unary length determines
whether we must copy the proposal, copy the entire menu, emit one zero,
or suppress output. The inner length never controls that choice. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {u : Nat}

def body (m : List (List (Fin u))) := m.flatMap proposal

def bodyCost (w : Nat) (m : List (List (Fin u))) :=
  (m.map fun xs => proposalCost w xs.length).sum + 1

theorem proposals (j : Job) (d : Frame) (m : List (List (Fin u))) (s : Word)
    (l : Log) (h : d.width = indexWidth u) :
    run (bodyCost d.width m) (state (.proposals j) d (body m ++ s) l m.length 0) =
      state j.next d s (l.write j.search j.copy (body m)) 0 0 := by
  induction m generalizing l with
  | nil => simp only [body,List.flatMap_nil,write_nil]; rfl
  | cons xs m ih =>
    rw [show body (xs::m) = proposal xs ++ body m by rfl,List.append_assoc,List.length_cons,
      bodyCost,List.map_cons,List.sum_cons,Nat.add_assoc,add,oneProposal _ _ _ _ _ _ h,
      ← bodyCost,ih,write_append]

def Job.inlineHeader (j : Job) := !j.search && !j.single

theorem outer (j : Job) (d : Frame) (s : Word) (l : Log) (n m : Nat) :
    run (n+1) (state (.outer j) d (putHeader n s) l m 0) =
      state (.proposals j) d s (l.write j.search j.inlineHeader (putHeader n [])) (m+n) 0 := by
  induction n generalizing l m with
  | zero =>
    cases j with
    | mk r f => cases r <;> cases f <;> rfl
  | succ n ih =>
    rw [run,show m+(n+1) = m+1+n by omega]
    have g := ih (l.write j.search j.inlineHeader [true]) (m+1)
    rw [write_append] at g
    cases j with
    | mk r f => cases r <;> cases f <;> exact g

def menu (m : List (List (Fin u))) := (Field.dest u).list.list.bits m

def menuCost (w : Nat) (m : List (List (Fin u))) :=
  2 + m.length + bodyCost w m

def Frame.bump (d : Frame) : Frame :=
  {d with players := d.players-1, used := d.used+1}

def Log.append (l : Log) (a : Bool) (x y : Word) : Log :=
  ⟨record a x l.trail, y.reverse ++ l.buf⟩

theorem append_seq (l : Log) (a : Bool) (x y z w : Word) :
    (l.append a x y).append a z w = l.append a (x ++ z) (y ++ w) := by
  cases a <;> simp [Log.append,record]

def emit (a : Bool) (m : List (List (Fin u))) : Word :=
  if m.length = 1 then (if a then body m else [false]) else (if a then [] else menu m)

theorem inspect (a : Bool) (d : Frame) (x : List (Fin u)) (xs : List (List (Fin u)))
    (s : Word) (l : Log) (h : d.width = indexWidth u) (k : 0 < d.players) :
    let m := x::xs
    let j : Job := ⟨a,m.length == 1⟩
    run (menuCost d.width m) (state (.players a) d (menu m ++ s) l 0 0) =
      state j.next d.bump s (l.append a (menu m) (emit a m)) 0 0 := by
  intro m j
  let f := l.append a [true] (if a then [] else [!j.single])
  have start : run 2 (state (.players a) d (menu m ++ s) l 0 0) =
      state (.outer j) d.bump (putHeader xs.length (body m ++ s)) f 1 0 := by
    rw [show menu m = putHeader (xs.length+1) [] ++ body m by rfl,
      List.append_assoc,← putHeader_append,List.nil_append]
    obtain ⟨o,r,p,n,z,w⟩ := d
    cases n with
    | zero => contradiction
    | succ n => cases xs <;> cases a <;> rfl
  rw [menuCost,add,add 2,start,show m.length = xs.length+1 by rfl,outer,
    show 1+xs.length = m.length by simp [m,Nat.add_comm]]
  have eqw : d.bump.width = indexWidth u := h
  change run (bodyCost d.bump.width m) _ = _
  rw [proposals _ _ _ _ _ eqw]
  congr 1
  rw [show menu m = putHeader m.length [] ++ body m by rfl]
  cases xs <;> cases a <;>
    simp [f,j,m,emit,Log.append,Log.write,record,Job.copy,Job.inlineHeader,
      menu,Field.list,Field.count,putHeader,body,proposal,List.append_assoc] <;> rfl

end ATL.Encoding.Listed.Forward.Common.Scanner
