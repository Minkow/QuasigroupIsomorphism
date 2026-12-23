import Quasigroup.FixedBlocks

/-! Projecting onto every block suffices when each preimage can
be chosen with support in the corresponding involution orbit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

namespace Matching
variable {E} (D : Matching E)

theorem generate [Fintype I] (H : Subgroup (ProductUnits E))
    (incl : H ≤ Layer.exactGroup (∀ i, E i))
    (hits : ∀ x ∈ Layer.exactGroup (∀ i, E i), ∀ i, ∃ f ∈ H, f.val i = x.val i ∧
        ∀ j, j ≠ i → j ≠ D.mate i → f.val j = 1) :
    H = Layer.exactGroup (∀ i, E i) := by
  refine le_antisymm incl ?_
  intro x hx
  suffices all : ∀ s : Finset I, (∀ j ∉ s, x.val j = 1) → x ∈ H by
    exact all Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro k
    have e : x = 1 := Units.ext (funext (fun j => k j (Finset.notMem_empty _)))
    rw [e]
    exact H.one_mem
  | @insert i s _ ih =>
    intro k
    obtain ⟨f,hf,e,off⟩ := hits x hx i
    have unit := Subgroup.mul_mem _ (Subgroup.inv_mem _ (incl hf)) hx
    have topi : (f⁻¹*x).val i = 1 := by
      change f⁻¹.val i * x.val i = 1
      rw [inv_eq E f x e]
      exact congrFun (Units.inv_mul x) i
    have rest : f⁻¹*x ∈ H := by
      apply ih unit
      intro j out
      by_cases p : j = i
      · exact p.symm ▸ topi
      by_cases q : j = D.mate i
      · subst j
        exact D.mate_one unit topi
      change f⁻¹.val j * x.val j = 1
      rw [inverse_one E f (off j p q),one_mul]
      exact k j (by simp [p,out])
    simpa only [mul_inv_cancel_left] using H.mul_mem hf rest

end Matching
end QIso.StarBlocks
