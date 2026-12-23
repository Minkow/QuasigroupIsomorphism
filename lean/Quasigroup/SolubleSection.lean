import Quasigroup.SolubleAffine

/-! Only the permutation image on the module needs to be soluble.
The kernel can act arbitrarily elsewhere. -/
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

variable {I : Type r} (σ : G →* Equiv.Perm I) {X : Type*} [AddCommGroup X]
   [DistribMulAction G M]

theorem section_action (R : letI := Adic.perm σ X; Section G (I → X) M) :
    σ.ker ≤ (additiveRep G M).ker := by
  letI := Adic.perm σ X
  intro g mem
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,a⟩ := R.onto y
  have b : g • x = x := by
    funext i
    change x (σ g⁻¹ i) = x i
    rw [map_inv,MonoidHom.mem_ker.mp mem,inv_one]
    rfl
  have t := R.equiv g a
  rw [b] at t
  exact R.unique t a

theorem section_soluble (sol : IsSolvable σ.range)
    (R : letI := Adic.perm σ X; Section G (I → X) M) :
    IsSolvable (Image G M) := by
  haveI : IsSolvable (G ⧸ σ.ker) :=
    solvable_of_solvable_injective (f := (QuotientGroup.quotientKerEquivRange σ).toMonoidHom)
      (QuotientGroup.quotientKerEquivRange σ).injective
  have le : σ.ker ≤ (additiveRep G M).rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact section_action σ R
  exact solvable_of_surjective (QuotientGroup.lift_surjective_of_surjective _ _
    (additiveRep G M).rangeRestrict_surjective le)

theorem prime_killed (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) M) :
    ∀ x : M, p • x = 0 := by
  letI := Adic.perm σ (ZMod p)
  intro y
  obtain ⟨x,m⟩ := R.onto y
  have k := R.nsmul m p
  have zero : p • x = 0 := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  rw [zero] at k
  exact R.unique k R.zero

end QIso.Mixed
