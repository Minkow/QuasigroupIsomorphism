import Quasigroup.ObstructionPlan
import Quasigroup.FiniteNorm

/-! Supply the affine step to the norm lifting procedure on a
faithfully represented finite algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Gluing MulOpposite Short
universe u v w t
variable {R : Type u} [Ring R] {F : Type v} [Field F] [Finite F] {m : ℕ}
    (ρ : R →+* Matrix (Fin m) (Fin m) F)
    {B : Type w} [Ring B] [StarRing B]
    (π : R →+* B) (faithful : Function.Injective ρ) (onto : Function.Surjective π)

variable [Finite R]

def Step.orbits {C : Type t} [Ring C] [StarRing C] (D : Step B C)
    (faithful : Function.Injective ρ) (onto : Function.Surjective π) : D.Affine := by
  letI : Finite B := Finite.of_surjective _ onto
  intro A gen q
  let U := (Set.toFinite (D.liftSet A)).toFinset
  have cover : groupOf U.toList = ⊤ := by
    have e : {g | g ∈ U.toList} = D.liftSet A := by ext; simp [U]
    rw [groupOf,e]
    exact D.liftSet_top gen
  let data := D.layer.search_bound ρ π faithful onto q
  let proc := Classical.choice data.choose_spec.2
  exact proc.solve U.toList cover

namespace FiniteNorm
open DirectRadical Filtration
variable [StarRing R] {p : ℕ}

def supply (faithful : Function.Injective ρ) (p : ℕ) : Requests R p := by
  intro _ n _
  letI := adjoint _ (stable (jac R) jac_star (n+1))
  letI := adjoint _ (stable (jac R) jac_star n)
  exact (advance (jac R) jac_star n).orbits ρ (cut _) faithful (Filtration.onto _)

def lift [Fact p.Prime] (faithful : Function.Injective ρ) (char : ∀ x : R, p • x = 0)
    (h : R) (fixed : star h = h) (base : Residue h) : Answer h :=
  (prepare char (supply ρ faithful p) h base).run fixed

end FiniteNorm
end QIso.Congruence
