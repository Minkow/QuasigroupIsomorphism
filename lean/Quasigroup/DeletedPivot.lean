import Quasigroup.DeletedTriple

/-! Private pivot coordinates certify independence after quotienting
by constants. A single reference letter suffices for all the pivots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short Finset
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]
  {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} {W : Submodule (ZMod p) V}
  {A : Finset I} {i j k l : I} {x : Space p I}


theorem pivots (m : Model H Q) (S : Finset I) (l : I)
    (z : S → Space p I) (ok : ∀ r, Q (z r) ∈ W) (zero : ∀ r, (z r).val l = 0)
    (nz : ∀ r, (z r).val r.val ≠ 0)
    (off : ∀ r t : S, r ≠ t → (z r).val t.val = 0) :
    S.card ≤ finrank (ZMod p) W := by
  letI : Finite V := Finite.of_surjective _ m.onto
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let f : S → W := fun r => ⟨Q (z r),ok r⟩
  have indep : LinearIndependent (ZMod p) f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a t r
    have tt : Q (∑ j, a j • z j) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      have e := congrArg Subtype.val t
      rw [Submodule.coe_sum] at e
      exact e
    have e := m.constant _ tt r.val l
    simp only [Submodule.coe_sum,sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
      zero,mul_zero,sum_const_zero] at e
    rw [sum_eq_single r] at e
    · exact (mul_eq_zero.mp e).resolve_right (nz _)
    · intro b _ h
      rw [off b r h,mul_zero]
    · simp
  simpa only [Fintype.card_coe] using indep.fintype_card_le_finrank

end QIso.CyclicScan.Deleted
