import Quasigroup.MillerBranches

/-! Join and compress exactly the coset of all global extensions of the current injection. The only fuel condition is the number of unassigned table elements. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)
variable (recOk : ∀ t : Partial α, s.keys.card < t.keys.card → t.Exact P Q (nextStep t))

include recOk in
theorem root_ok (hx : x ∉ s.keys) :
    s.Exact P Q (d.gather (d.list.map (offer nextStep s hx))) := by
  let l := d.list.map (offer nextStep s hx)
  have q := Records.union_correct (s.goal P Q) (l.map Outcome.state)
    (d.options_ok P Q nextStep s recOk hx)
  exact fun f => (q f).trans (shrink_eq (Sims.faithful d.full) (Soluble.gather l).state f).symm

include recOk in
theorem step_ok : s.Exact P Q (d.step P Q nextStep s) := by
  unfold step
  split
  next =>
    cases d.next P s.keys with
    | done h => exact s.leaf_ok P Q h
    | product x y i j h => exact force_ok P Q nextStep s recOk i j h
    | root x h _ => exact d.root_ok P Q nextStep s recOk h
  next h => exact s.bad P Q h

theorem correct (k : ℕ) (room : Fintype.card α ≤ s.keys.card + k) :
    s.Exact P Q (d.search P Q k s) := by
  induction k generalizing s with
  | zero =>
    have t := card_le_univ s.keys
    have e := eq_univ_of_card s.keys (by omega)
    exact s.leaf_ok P Q (fun x => e.symm ▸ mem_univ x)
  | succ k ih =>
    rw [search]
    exact d.step_ok P Q _ _ fun t h => ih t (by omega)

theorem exact_solve : (Stack.target P Q).Matches (d.solve P Q).state := by
  apply (Records.matches_iff _ _).mpr
  have v := d.correct P Q (Partial.empty α) (Fintype.card α) (by omega)
  intro f
  exact (show P.Iso Q f ↔ (Partial.empty α).allows P Q f from
    ⟨fun h => ⟨h,fun _ e => (notMem_empty _ e).elim⟩,fun h => h.1⟩).trans (v f)

theorem decision : (d.solve P Q).state = none ↔ ¬ ∃ f, P.Iso Q f := by
  have v := d.exact_solve P Q
  cases e : (d.solve P Q).state with
  | none =>
    rw [e] at v
    exact iff_of_true rfl v
  | some a =>
    rw [e] at v
    exact iff_of_false (by simp) (fun h => h ⟨a.1,v.1⟩)

end Order

end QIso.Miller

