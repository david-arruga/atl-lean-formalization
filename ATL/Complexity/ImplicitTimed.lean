import ATL.Complexity.ImplicitEmit

/-! A nonempty output forces a real stack port. Read that port
after paid setup using the ordinary one-tape writer simulation. -/
namespace ATL.Complexity.Implicit.Projection
open Encoding ATSStack ATSRetained ATSRetained.Family ATSOracleTape.Setup
variable {n a : Nat} (M : Machine n a)

theorem port {f : Word → Word} {s j e : Nat} (h : Writes s j e f) (pos : f [] ≠ []) :
    HardWriter.Timed f := by
  obtain ⟨Q,K,lq,lk,G,wire,ports,d,g⟩ := h
  have t : Suffix s j e (fun w _ _ _ => f w) := by
    cases b : ports () with
    | none =>
      obtain ⟨y,_,_,r⟩ := g []
      have u := congrFun r ()
      simp [Program.route,b,ATSRetained.single,pos] at u
    | some i =>
      refine ⟨Q,K,Bool,lq,lk,inferInstance,G,id,id,wire,i,id,d,fun _ => rfl,?_⟩
      intro w
      obtain ⟨y,p,v,r⟩ := g w
      refine ⟨y,true,p,v,?_⟩
      simpa only [Program.project,List.map_id,bytes,Program.route,b,Option.map_some,
        Option.getD_some,ATSRetained.single] using congrFun r ()
  exact t.timed

theorem timed (s j d : Nat) : HardWriter.Timed (writer M s j d) := by
  let e := ATSSequential.exponent s j d
  let C := source s j e
  let H := fun w : Word => (w.length+2)^e
  let p := fun w : Word => (w.length+2)^s
  let k := fun w : Word => (w.length+2)^j
  have b : Num C H := input C (some Axis.horizon)
  have x : Num C p := input C (some Axis.rounds)
  have y : Num C k := input C (some Axis.witness)
  have z : Emit C id := input C (some Axis.word)
  have u := emitAll (countNum n a b (plus x y)) x (formulaOf M b (plus x y) z)
    (fun _ => by unfold ATSVerifier.count; omega)
  apply port ((source_iff s j e _).mp u)
  intro g
  have l := congrArg List.length g
  simp only [Wire.exact_length,List.length_nil] at l
  omega

theorem hardness {L : Language} (h : Class L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w, (Wire.Pre (f w) ↔ L w) ∧ (Wire.Holds (f w) ↔ L w) := by
  obtain ⟨V,s,j,⟨d,n,a,M,dec⟩,ok⟩ := h
  refine ⟨_,timed M s j d,fun w => ?_⟩
  have t := correct M dec s j w
  exact ⟨t.1.trans (ok w).symm,t.2.trans (ok w).symm⟩

end ATL.Complexity.Implicit.Projection
