import Quasigroup.MixedBudget
import Quasigroup.MixedData

/-! A matrix solver receives a section of the original ambient
module and the actual homomorphism on the surviving source subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

abbrev MatrixSolver (C : Type w) [Group C] (M : Type v) [AddCommGroup M]
    [DistribMulAction C M] :=
  ∀ (Y : Type v) [AddCommGroup Y] [Finite Y] [DistribMulAction C Y], Section C M Y →
    ∀ (J : Type u) [Group J] [Finite J] [DistribMulAction J Y], Input J →
      ∀ (π : J →* C), (∀ (g : J) (x : Y), g • x = π g • x) →
        ∀ (P : Patch J Y) (w : Y), P.Solution w

def MatrixSolver.down {Y : Type v} [AddCommGroup Y] [DistribMulAction C Y]
    (solve : MatrixSolver.{u,v,w} C M) (q : Section C M Y) : MatrixSolver.{u,v,w} C Y :=
  fun Z _ _ _ s => solve Z (q.trans s)

abbrev Program (C : Type w) [Group C] (D : Type r) [Group D]
    (M : Type v) [AddCommGroup M] [DistribMulAction C M] [DistribMulAction D M] (N : ℕ) :=
  ∀ (J : Type u) [Group J] [Finite J] [DistribMulAction J M], Input J → Maps J C D M →
    ∀ (P : Patch J M) (w : M), P.Counted w (budget N (width M))

def zero [Subsingleton M] : Program.{u,v,w,r} C D M N := by
  intro J _ _ _ x _ P w
  refine ⟨⟨Reply.yes 1 {g | g ∈ x.gens},fun g => ?_⟩,0,Nat.zero_le _⟩
  change _ ↔ (1:J)⁻¹*g ∈ groupOf x.gens
  rw [x.all]
  exact iff_of_true (Subsingleton.elim _ _) (Subgroup.mem_top _)

end QIso.Mixed
