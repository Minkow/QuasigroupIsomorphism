import Supplement.ClassicalForms
import Supplement.ProjectiveTransport
import Quasigroup.JointNaturalActions

/-!
# Recognition of the two large images in Proposition 9.4

Perfection turns containment of commutators into equality with the derived
group of the full group. The strict power test is used separately on each
side of a projective comparison.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe u v w

structure MatrixImage (p : ℕ) {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
    (ρ : G →* AddAut V) where
  K : Type v
  [field : Field K]
  [finite : Finite K]
  [characteristic : CharP K p]
  [module : Module K V]
  degree : 35 < finrank K V
  rep : G →* (V ≃ₗ[K] V)
  faithful : Function.Injective rep
  forget : additive rep = ρ
  J : Subgroup (V ≃ₗ[K] V)
  kind : Classical K V J
  image : rep.range = ⁅J,J⁆

attribute [instance] MatrixImage.field MatrixImage.finite
  MatrixImage.characteristic MatrixImage.module

theorem perfect_sandwich {G : Type u} [Group G] {H : Type v} [Group H]
    {ρ : G →* H} {J : Subgroup H}
    (perf : ⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ = ⊤) (hi : ρ.range ≤ J)
    (lo : ⁅J,J⁆ ≤ ρ.range) : ρ.range = ⁅J,J⁆ := by
  have e : ⁅ρ.range,ρ.range⁆ = ρ.range := by
    rw [MonoidHom.range_eq_map,←map_commutator,perf]
  exact le_antisymm (e.symm.le.trans (commutator_mono hi hi)) lo

open Tensor Tensor.Problem Tensor.Problem.Invariants Tensor.Problem.Frames
  Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {R : Subgroup Q.Marginal} {K : Type v} [Field K] [Module K Q.X]

def linearAction (e : Over K R) : R →* (Q.X ≃ₗ[K] Q.X) where
  toFun := asLinear e
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem degree_bound (large : Large R) (e : Over K R) : 35 < finrank K Q.X := by
  by_contra! h
  apply large.order.not_ge
  refine (order_bound e).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_)
  rw [mul_comm 35]
  exact Nat.mul_le_mul_left _ h

/-- Taking the determinant of a commutator only uses that its target
is commutative. The determinant lives over the actual matrix field. -/
theorem linear_image (large : Large R) (e : Over K R) (sl : ContainsSL K R) :
    (linearAction e).range = ⁅(⊤ : Subgroup (Q.X ≃ₗ[K] Q.X)),(⊤ : Subgroup (Q.X ≃ₗ[K] Q.X))⁆ := by
  refine perfect_sandwich large.quasi.perfect le_top (commutator_le.mpr ?_)
  intro f _ g _
  have d : LinearEquiv.det ⁅f,g⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have det : LinearMap.det (⁅f,g⁆ : Q.X ≃ₗ[K] Q.X).toLinearMap = 1 := by
    rw [← LinearEquiv.coe_det,d,Units.val_one]
  obtain ⟨a,h⟩ := sl _ det
  exact ⟨a,LinearEquiv.ext fun x => (h x).symm⟩

theorem form_image (large : Large R) (O : Polar.Model K Q.X) (s : Standard R O) :
    (linearAction s.linear).range = ⁅fullGroup O,fullGroup O⁆ := by
  apply perfect_sandwich large.quasi.perfect
  · rintro _ ⟨g,rfl⟩
    exact ⟨fun x y => s.fixes _ g.property y x, s.quadratic _ g.property⟩
  apply commutator_le.mpr
  intro f hf g hg
  obtain ⟨a,h⟩ := s.rich f g ⟨fun x y => hf.1 y x,hf.2⟩ ⟨fun x y => hg.1 y x,hg.2⟩
  exact ⟨a,LinearEquiv.ext h⟩

def from_full (large : Large R) (e : Over K R) (J : Subgroup (Q.X ≃ₗ[K] Q.X))
    (kind : Classical K Q.X J) (im : (linearAction e).range = ⁅J,J⁆) :
    MatrixImage p (action R) := by
  letI : Nontrivial Q.X := finrank_pos_iff.mp large.positive
  exact {
    K := K
    finite := field_finite K Q.X
    characteristic := field_characteristic K Q.X
    degree := degree_bound large e
    rep := linearAction e
    faithful := fun _ _ h => Subtype.ext (Subtype.ext
      (AddEquiv.ext fun x => DFunLike.congr_fun h x))
    forget := MonoidHom.ext fun _ => AddEquiv.ext fun _ => rfl
    J := J
    kind := kind
    image := im }

theorem matrix_image (large : Large R) : Nonempty (MatrixImage p (action R)) := by
  rcases large.natural with ⟨L,field,mod,e,sl⟩ | ⟨L,field,mod,fin,O,s⟩
  · exact ⟨from_full large e ⊤ .linear (linear_image large e sl)⟩
  exact ⟨from_full large s.linear (fullGroup O) (Forms.classify O) (form_image large O s)⟩

end QIso.Supplement
