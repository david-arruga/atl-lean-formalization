import ATL.Complexity.ATSServiceTrace

/-! Locality of an adaptive run. Matching the answers on the words
in the first run suffices for identical observations, including
the intermediate masks and every subsequent query. No assumption
is needed on either oracle outside those words. -/
namespace ATL.Complexity.ATSService
open Encoding ATSOracle
section
variable (x : Source) (a b : Service x)

private def agrees (log : List (Event x)) :=
  ∀ e ∈ log, a e.coalition e.target e.state = b e.coalition e.target e.state

private theorem agrees_append (l r : List (Event x)) :
    agrees x a b (l ++ r) ↔ agrees x a b l ∧ agrees x a b r := by
  simp only [agrees,List.forall_mem_append]

private theorem agrees_prior (l r : Observed x) :
    agrees x a b (prior x l r).log ↔ agrees x a b l.log ∧ agrees x a b r.log :=
  agrees_append ..

private theorem replay_batch (c : Team x) (t : Region x)
    (h : agrees x a b (events x a c t).toList) :
    events x a c t = events x b c t := by
  apply Vector.ext
  intro i hi
  have g := h _ (List.getElem_mem (l := (events x a c t).toList)
    (n := i) (by simpa using hi))
  simp only [Vector.getElem_toList,events,Vector.getElem_ofFn] at g ⊢
  rw [g]

private theorem replay_rounds (c : Team x) (g : Gate x) (t : Region x) (n : Nat)
    (h : agrees x a b (record x a c g t n).log) :
    record x a c g t n = record x b c g t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [record,agrees_append] at h
    simp only [record]
    rw [replay_batch x a b _ _ h.2,ih h.1]

private theorem replay_tree (f : Tree x)
    (h : agrees x a b (observeTree x a f).log) :
    observeTree x a f = observeTree x b f := by
  induction f with
  | atom i => rfl
  | neg f ih =>
    simp only [observeTree,agrees_prior] at h
    simp only [observeTree]
    rw [ih h.1]
  | disj f g ih jh =>
    simp only [observeTree,agrees_prior] at h
    simp only [observeTree]
    rw [ih h.1,jh h.2.1]
  | next c f ih =>
    simp only [observeTree,agrees_prior] at h
    simp only [observeTree]
    rw [replay_rounds x a b _ _ _ _ h.2,ih h.1]
  | always c f ih =>
    simp only [observeTree,agrees_prior] at h
    simp only [observeTree]
    rw [replay_rounds x a b _ _ _ _ h.2,ih h.1]
  | «until» c f g ih jh =>
    simp only [observeTree,agrees_prior] at h
    simp only [observeTree]
    rw [replay_rounds x a b _ _ _ _ h.2.2,ih h.1,jh h.2.1]

end

theorem replay (oracle other : Oracle) (x : Source)
    (h : ∀ w ∈ queries oracle x, oracle w = other w) :
    observe x (service oracle x) = observe x (service other x) := by
  apply replay_tree
  intro e he
  exact Prod.ext (h _ (event oracle x e he).2.1) rfl

theorem replay_result (oracle other : Oracle) (x : Source)
    (h : ∀ w ∈ queries oracle x, oracle w = other w) :
    queries oracle x = queries other x ∧
    total x (service oracle x) = total x (service other x) ∧
    (run x (view x (service oracle x))).out = (run x (view x (service other x))).out := by
  have e := replay oracle other x h
  simp only [queries,history,total,invoice,run_work,← erasure,e,true_and]

end ATL.Complexity.ATSService
