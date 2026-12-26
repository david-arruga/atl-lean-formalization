import ATL.Satisfiability.TreeSweeps

/-! Eager setup of the pair solver. The powers used by the executable
are computed by counted multiplication. The lists of directions, states,
letters, actions and valid positions each have one producer. Both the
construction of actions and all subsequent trials borrow the same lists. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Generate FinalTree Model.Moore
variable {n p k : Nat}

def power (b : Nat) : Nat → Bill Nat
  | 0 => ⟨1,1⟩
  | n+1 =>
    let t := power b n
    ⟨t.out*b,t.probes+3⟩

theorem power_spec (b n : Nat) : power b n = ⟨b^n,3*n+1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,ih,Nat.pow_succ]
    simp only [Bill.mk.injEq,true_and]
    omega

def menu (n m : Nat) : Bill Nat :=
  let t := power 2 n
  ⟨(4*m)*(1+t.out*2)+1,t.probes+5⟩

theorem menu_spec (n m : Nat) : menu n m = ⟨uniformMoves n m,3*n+6⟩ := by
  rw [menu,power_spec]
  rfl

/-- Only the result of the loop supplies the runtime length. -/
def directionsList (n k : Nat) : Bill (List (Dir n k)) :=
  let t := power k n
  let u := indices t.out
  have e : t.out = k^n := congrArg Bill.out (power_spec k n)
  ⟨cast (congrArg (fun x => List (Fin x)) e) u.out,t.probes + u.probes⟩

theorem range_cast {i j : Nat} (h : i = j) :
    cast (congrArg (fun x => List (Fin x)) h) (List.finRange i) = List.finRange j := by
  subst i
  rfl

theorem directions_spec (n k : Nat) :
    Pays (directionsList n k) (List.finRange (k^n)) (3*n+1 + (2*k^n+1)) := by
  simp only [Pays,directionsList,power_spec,range_cast,(indices_spec ..).1,(indices_spec ..).2,
    Nat.le_refl,and_self]

def alphabet (p : Nat) := (indices p).bind selections
def alphabetCost (p : Nat) := 2*p + 1 + selectCost p

theorem alphabet_spec (p : Nat) : Pays (alphabet p) (letters p) (alphabetCost p) := by
  have a := selections_spec (List.finRange p)
  rw [List.length_finRange] at a
  refine Pays.thenDo (x := List.finRange p)
    ⟨(indices_spec p).1,Nat.le_of_eq (indices_spec p).2⟩ ⟨a.1,?_⟩
  unfold selectCost
  omega

def build (k : Nat) (f : InputFormula n p) : Bill (Cache n p k) :=
  let qs := Prepare.sign f
  let ds := directionsList n k
  let ls := alphabet p
  let zs := actions qs.out ls.out ds.out
  let cs := Generate.domain qs.out good
  ⟨⟨qs.out,ds.out,zs.out,cs.out.2,cs.out.1⟩,
    qs.probes + ds.probes + ls.probes + zs.probes + cs.probes + 1⟩

def cacheCost (n m p h d : Nat) :=
  5*m + (3*n+1 + (2*d+1)) + alphabetCost p + actionCost h (2^p) d + domainCost h + 1

theorem build_spec (hk : 0 < k) (f : InputFormula n p) :
    Pays (build k f) (ready hk f)
      (cacheCost n f.decode.nodeCount p (signed f).length (k^n)) := by
  have b := directions_spec n k
  have l := alphabet_spec p
  have z := actions_spec (signed f) (letters p) (k^n)
  have size : (letters p).length = 2^p := by rw [letters,subsets_length,List.length_finRange]
  rw [size] at z
  have c : Pays (Generate.domain (signed f) good)
      (3^(signed f).length,(data hk f).domain) (domainCost (signed f).length) :=
    domain_spec (data hk f)
  simp only [Pays,build,Prepare.sign_out,Prepare.sign_count,b.1,l.1,z.1,c.1]
  exact ⟨rfl,Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) b.2) l.2) z.2) c.2)⟩

def run (hk : 0 < k) (f : InputFormula n p) : Bill Bool :=
  (build k f).bind fun r => reserve (execute hk r (false,f)) 1

def cost (n m p d : Nat) :=
  cacheCost n m p (2*m) d + (executionCost n m p (2*m) d + 1)

theorem run_spec (hk : 0 < k) (f : InputFormula n p) :
    Pays (run hk f) (data hk f).nonemptyB (cost n f.decode.nodeCount p (k^n)) := by
  have h : (signed f).length = 2 * f.decode.nodeCount := by
    rw [← signed_map,List.length_map,states_length]
  have u := build_spec hk f
  have v := execute_spec hk f
  rw [h] at u v
  exact u.thenDo (reserve_spec v 1)

end ATL.TreeAutomaton.Eval.Run
