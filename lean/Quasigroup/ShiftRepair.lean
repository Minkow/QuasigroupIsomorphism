import Quasigroup.RepairSearch
import Quasigroup.ShiftCocycle

/-! Restoring an equality on all free rows after obtaining an
answer to the equations in the primary quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)

open Short Schreier Gluing

namespace Layer
variable {P} {N : Subgroup G} [N.Normal] (d : P.Layer N) [Finite R] [DecidableEq R]
    (L : List I) (cap : ℕ) (S : List N) (member : G → List G → Bool)
    (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (gen : groupOf S = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)

include d ok gen all bound
theorem repair (b c : I → R) (s : State G) (approx : (reply s).Correct (P.Equation b c)) :
    (reply (Repair.compute N (P.error b) L cap S member (c-b) s)).Correct
      (fun g => P.move g b = c) := by
  letI := P.linearAll
  let U := P.allPatch b
  have law (n) (h : n ∈ N) (g : G) : P.error b (n*g) = P.error b n + P.error b g := by
    rw [← P.value_all b]
    exact d.quiet.add U (by rw [QuotientGroup.ker_mk']; exact h) g
  let f := Repair.search N (P.error b) L cap S member
  have fix : U.Correction (QuotientGroup.mk' N).ker f := by
    rw [QuotientGroup.ker_mk']
    exact Repair.correction N _ L cap S member ok U (P.value_all b) gen all bound law
  have fine := d.quiet.restored U fix (c-b) s
    (fun g => (d.equation b c g).symm.trans (approx g))
  have e : U.error = P.error b := P.value_all b
  rw [e] at fine
  intro g
  exact (show P.move g b = c ↔ P.error b g = c - b from sub_left_inj.symm).trans (fine g)

theorem repair_system {K : Type t} [Fintype K] {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k} (split : Split φ) (b c : I → R) (s : State G)
    (approx : (reply s).Correct (P.System b c φ)) :
    (reply (Repair.compute N (P.error b) L cap S member (c-b) s)).Correct
      (fun g => P.move g b = c) :=
  d.repair L cap S member ok gen all bound b c s
    (fun g => (P.recombine b c split g).symm.trans (approx g))

end Layer

end Action
end QIso.Shifts
