import Quasigroup.EliminationBlocks
import Quasigroup.PrincipalTransfer
import Quasigroup.TensorAction

/-! Compute a potential by a consistent system on the generators. The
vanishing theorem is only used to prove consistency. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Elimination
open Gluing Gluing.Patch Short Tensor Module
universe u v w t i r
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    {n : ℕ} (e : W ≃ₗ[ZMod p] (Fin n → ZMod p))
    (P : Patch G M) (S : List G) (θ : M →+ W)

def difference (p : ℕ) (W : Type w) [AddCommGroup W] [Module (ZMod p) W]
    [DistribMulAction G W] (g : G) : W →ₗ[ZMod p] W :=
  operator p W g - LinearMap.id

def potential := solution e e S (difference p W) (fun g => θ (P.error g))

theorem sufficient (gen : groupOf S = ⊤) (eqv : ∀ (g : G) x, θ (g • x) = g • θ x)
    (known : ∃ z, P.Equations S θ z) :
    P.Equations S θ (potential e P S θ) := by
  obtain ⟨z,t⟩ := known
  have ok : ∃ y : W, ∀ g ∈ S, difference p W g y = θ (P.error g) :=
    ⟨z,fun g m => (t.checked g m).2.symm⟩
  exact ⟨gen,fun g m => ⟨eqv g,(solution_ok e e S _ _ ok g m).symm⟩⟩

theorem potential_ok (gen : groupOf S = ⊤) (eqv : ∀ (g : G) x, θ (g • x) = g • θ x)
    (h : HOneZero G W) : P.Equations S θ (potential e P S θ) :=
  sufficient e P S θ gen eqv (h.equations P S gen θ eqv)

theorem potential_rows :
    (blocks e S (difference p W) (fun g => θ (P.error g))).length = S.length * n :=
  block_count _ _ _ _

end QIso.Elimination
