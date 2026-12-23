import Quasigroup.JointCommutant

/-! A nontrivial irreducible group has no nonzero invariant additive functionals, including with a vector-valued target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Invariants
open commuting
variable {D : Type t} [AddCommGroup D] [Module (ZMod p) D]
  {B : Q.X → Q.X → D} {q : Q.X → D}

def Fixed (R : Subgroup Q.Marginal) (q : Q.X → D) :=
  ∀ g ∈ R, ∀ x, q (g.val x) = q x

theorem moves (big : 1 < Nat.card R) : ∃ g ∈ R, ∃ x : Q.X, g.val x ≠ x := by
  by_contra! h
  haveI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp big
  obtain ⟨g,hg⟩ := exists_ne (1 : R)
  exact hg (Subtype.ext (Subtype.ext (AddEquiv.ext (h g.val g.property))))

theorem vanishes (irr : ¬ Reducible (Q.preimage R) p Q.X) (big : 1 < Nat.card R)
    (ℓ : Q.X →ₗ[ZMod p] D) (fix : Fixed R ℓ) (x : Q.X) : ℓ x = 0 := by
  have st : Stable (Q.preimage R) (LinearMap.ker ℓ) := by
    intro g z h
    exact LinearMap.mem_ker.mpr ((fix _ (show Q.singleMap g.val ∈ R from g.property) z).trans
      (LinearMap.mem_ker.mp h))
  have lo : LinearMap.ker ℓ ≠ ⊥ := by
    intro e
    obtain ⟨a,ha,y,hy⟩ := moves big
    exact hy (LinearMap.ker_eq_bot.mp e (fix a ha y))
  have t : LinearMap.ker ℓ = ⊤ := Classical.byContradiction fun h => irr ⟨_,st,lo,h⟩
  exact LinearMap.mem_ker.mp (by rw [t]; trivial)

theorem equal_additive (irr : ¬ Reducible (Q.preimage R) p Q.X) (big : 1 < Nat.card R)
    (add : ∀ x y, q (x+y) = q x + q y) (fix : Fixed R q) (x : Q.X) : q x = 0 :=
  vanishes irr big ((AddMonoidHom.mk' q add).toZModLinearMap p) fix x

end Invariants

end QIso.Tensor.Problem
