import Quasigroup.EliminationCollect

/-! Return the map and its two specifications together, so a consumer
can reason about the kernel without reducing the elimination code. -/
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

variable [Module (ZMod p) M]

    (q : (M →ₗ[ZMod p] W) ≃ₗ[ZMod p] (Fin n → ZMod p))

structure Kit (p : ℕ) [Fact p.Prime] (G M W : Type*) [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W] (n : ℕ) where
  map : M →+ (Fin n → W)
  law : ∀ (g : G) x, map (g • x) = g • map x
  kernel : map.ker = invisible G p M W

def kit (gen : groupOf S = ⊤) : Kit p G M W n :=
  ⟨allTests S q,tests_act S q gen,invisible_ker S q gen⟩

namespace Kit

variable (A : Kit p G M W n)

theorem stable : InvariantUnder G A.map.ker := by
  intro g x m
  rw [AddMonoidHom.mem_ker,A.law,AddMonoidHom.mem_ker.mp m,smul_zero]

theorem compare {d : ℕ} (B : Kit p G M W d) : A.map.ker = B.map.ker := by
  rw [A.kernel,B.kernel]

end Kit

end QIso.Elimination
