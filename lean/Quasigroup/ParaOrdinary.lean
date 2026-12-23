import Quasigroup.ParaNormalize

/-! Average the two successive corrections over the cosets of the
parabolic. The index, rather than the order of the group, must be prime to p. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

open Gluing Gluing.Patch
attribute [local instance] BlockTest.adjoint
attribute [local instance 2000] BlockTest.adjointSmul

open BlockTest Standard Tensor
open scoped TensorProduct
attribute [local instance] naturalAction contra Tensor.diagonal
variable {p : ℕ} [Fact p.Prime] [Finite K] [Module (ZMod p) K]
    {ψ : K →+ ZMod p} (one : ψ 1 = 1)

variable [CharP K p] (large : 9 ≤ Fintype.card I) [Finite G] (index : ¬ p ∣ B.part.index)
include large index

theorem vector_vanish : HOneZero G (V I K) := by
  intro P
  obtain ⟨ψ,hψ⟩ := SmallIndex.coordinate p K
  obtain ⟨z,r⟩ := B.origin hψ large P
  let D := P.changeOrigin z
  have a : ∀ g, D.error (B.levi g) = 0 :=
    fun g => (P.changed_zero z (B.levi g)).mpr (r _)
  apply P.combine_origins (z := z)
  refine average_cosets (p := p) (B.local_all D 0 ?_ ?_) index
  · intro g
    rw [a,smul_zero,sub_zero]
  intro X m
  rw [B.local_vector (by omega) D a X m,smul_zero,sub_zero]

theorem end_vanish : HOneZero G (A I K) := by
  intro P
  obtain ⟨ψ,hψ⟩ := SmallIndex.coordinate p K
  obtain ⟨z,r⟩ := B.origin_end hψ large P
  let D := P.changeOrigin z
  have a : ∀ g, D.error (B.levi g) = 0 :=
    fun g => (P.changed_zero z (B.levi g)).mpr (r _)
  obtain ⟨c,d⟩ := B.local_end (by omega) D a
  apply P.combine_origins (z := z)
  letI : Module (ZMod p) (A I K) := primeSpace p K (A I K)
  refine average_cosets (p := p) (B.local_all D (potential c) ?_ d) index
  intro g
  rw [B.fixes_potential,a,sub_self]

theorem square_vanish : HOneZero G (V I K ⊗[ZMod p] V I K) := by
  obtain ⟨ψ,hψ⟩ := SmallIndex.coordinate p K
  exact (B.tensorMap hψ).pull (B.end_vanish large index)

end Frame
end QIso.Parabolic
