import Supplement.LinearPair.Quotients
import Supplement.CentralLift
import Supplement.Realization.LinearCase
import Supplement.Outer.Classical

/-!
# The projective model for a simple image of SL

The kernel of a map onto a nonabelian simple group is exactly the
scalar center. We connect the coordinate model to the derived group
of all linear transformations, retaining the same base field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open _root_.Matrix Module Subgroup
universe u v
variable {K : Type v} [Field K] [Finite K] {n : ℕ}

theorem LinearImage.coordinates (hi : 5 ≤ n) :
    Nonempty (SpecialLinearGroup (Fin n) K ≃* Recognition.Special K (Fin n → K)) := by
  have hi' : 5 ≤ finrank K (Fin n → K) := by rwa [finrank_pi,Fintype.card_fin]
  rw [Recognition.Special,special_derived hi']
  have well (a : SpecialLinearGroup (Fin n) K) :
      SpecialLinearGroup.toLin' a ∈ LinearEquiv.det.ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det,SpecialLinearGroup.toLin'_to_linearMap,
      ← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact a.property
  let f := SpecialLinearGroup.toLin'.codRestrict LinearEquiv.det.ker well
  refine ⟨MulEquiv.ofBijective f ⟨fun _ _ h =>
    SpecialLinearGroup.toLin'_injective (congrArg Subtype.val h),?_⟩⟩
  intro g
  have d : LinearMap.det g.val.toLinearMap = 1 := by
    rw [←LinearEquiv.coe_det,MonoidHom.mem_ker.mp g.property]; rfl
  let r : SpecialLinearGroup (Fin n) K :=
    ⟨LinearMap.toMatrix' g.val.toLinearMap,by rw [LinearMap.det_toMatrix',d]⟩
  refine ⟨r,Subtype.ext ?_⟩
  apply LinearEquiv.toLinearMap_injective
  exact _root_.Matrix.toLin'_toMatrix' g.val.toLinearMap

theorem LinearImage.projective {T : Type v} [Group T] [IsSimpleGroup T]
    (l : LinearImage T) (na : Diagonal.Nonabelian T) :
    ∃ (F : Type v) (_ : Field F) (_ : Finite F) (m : ℕ), 5 ≤ m ∧
      Nonempty (T ≃* Realization.LinearQuotient F (Fin m → F)) := by
  obtain ⟨F,_,_,m,h,f,onto⟩ := l
  have ne : f.ker ≠ ⊤ := by
    obtain ⟨a,k⟩ := exists_ne (1 : T)
    obtain ⟨b,rfl⟩ := onto a
    exact fun e => k (MonoidHom.mem_ker.mp (e.symm ▸ mem_top b))
  have e := central_kernel na f onto (Special.central (by rwa [Fintype.card_fin]) ne)
  obtain ⟨s⟩ := LinearImage.coordinates (K := F) h
  exact ⟨F,inferInstance,inferInstance,m,h,⟨(QuotientGroup.quotientKerEquivOfSurjective f onto).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq e).trans (centralQuotient s))⟩⟩

end QIso.Supplement

/-!
# The outer series for projective special linear groups

The ordinary point geometry only needs a vector outside the span
of four prescribed vectors. No estimate for the Witt index occurs.
The same realization bound also supplies the permutation order proof.
-/
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Recognition Realization

variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]

namespace Outer

theorem ordinary_realizations (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 4 < finrank K V) :
    ∀ a, Realizes (Recognition.Special K V).subtype a := by
  have pe : Separation.Perfect (⊤ : Subgroup (Recognition.Special K V)) := by
    apply perfect_subgroup
    rw [Recognition.Special,special_derived hi]
    exact special_perfect hi
  have gen : Subgroup.closure (linearGenerators K V) = ⊤ :=
    top_unique (fun a _ => linear_case p hi a)
  apply realizes_of_generators gen
  intro a m
  rcases m with ⟨_,h⟩|⟨_,_,h⟩
  · exact Or.inl (h.lift pe)
  exact Or.inr (h.lift pe)

theorem ordinary_series (hi : 4 < finrank K V) :
    derivedSeries (Factors.Out (LinearQuotient K V)) 3 = ⊥ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  exact below_inner 2 (linear_series p (ordinary_realizations p hi)) le_rfl

end Outer

theorem LinearImage.solvable {T : Type v} [Group T] [IsSimpleGroup T]
    (l : LinearImage T) (na : Diagonal.Nonabelian T) : IsSolvable (Factors.Out T) := by
  obtain ⟨F,_,_,m,h,⟨e⟩⟩ := l.projective na
  have d : 4 < finrank F (Fin m → F) := by rw [finrank_pi,Fintype.card_fin]; omega
  exact Outer.transport e.symm ⟨3,Outer.ordinary_series d⟩

end QIso.Supplement
