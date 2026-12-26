import Supplement.AbsoluteAction

/-!
# Existence and uniqueness of the extended action

The representation input is applied to an absolutely irreducible action.
For every extension field we construct the group representation in
coordinates and prove irreducibility using the previously established
density theorem.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Finset
universe u v w
variable {G : Type u} [Group G] {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {C Z : Type w} [Field C] [Algebra K C] [AddCommGroup Z] [Module C Z]

namespace ScalarChart
variable (A : ScalarChart K V C Z)

theorem base_sum (x : V) : ∑ i, A.base x i • A.unit i = x := by
  apply A.base.injective
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,A.unit_coord]
  simp

def extendMap (f : End K V) : End C Z where
  toFun z := ∑ i, A.ext z i • A.incl (f (A.unit i))
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

theorem extendMap_incl (f : End K V) (x : V) :
    A.extendMap f (A.incl x) = A.incl (f x) := by
  change ∑ i, A.ext (A.incl x) i • A.incl (f (A.unit i)) = _
  calc
    _ = A.incl (f (∑ i, A.base x i • A.unit i)) := by
      simp only [map_sum,map_smul,A.scale,A.coords]
    _ = _ := by rw [A.base_sum]

theorem agree {f g : End C Z} (e : ∀ x, f (A.incl x) = g (A.incl x)) : f = g := by
  apply LinearMap.ext
  intro z
  rw [←A.expand z]
  simp only [map_sum,map_smul,e]

variable (ρ : G →* AddAut V) (lin : ∀ g (c : K) x, ρ g (c • x) = c • ρ g x)

def element (g : G) : End C Z :=
  A.extendMap { (ρ g).toAddMonoidHom with map_smul' := lin g }

theorem element_incl (g : G) (x : V) : A.element ρ lin g (A.incl x) = A.incl (ρ g x) :=
  A.extendMap_incl _ x

theorem element_one : A.element ρ lin 1 = 1 := by
  apply A.agree
  intro x
  rw [A.element_incl,map_one]
  rfl

theorem element_mul (g h : G) :
    A.element ρ lin (g*h) = A.element ρ lin g * A.element ρ lin h := by
  apply A.agree
  intro x
  rw [A.element_incl,map_mul,Module.End.mul_apply,A.element_incl,A.element_incl]
  rfl

def extended : G →* (Z ≃ₗ[C] Z) where
  toFun g := {
    __ := A.element ρ lin g
    invFun := A.element ρ lin g⁻¹
    left_inv := fun z => by
      change (A.element ρ lin g⁻¹ * A.element ρ lin g) z = z
      rw [←A.element_mul,inv_mul_cancel,A.element_one]
      rfl
    right_inv := fun z => by
      change (A.element ρ lin g * A.element ρ lin g⁻¹) z = z
      rw [←A.element_mul,mul_inv_cancel,A.element_one]
      rfl }
  map_one' := LinearEquiv.ext fun x => DFunLike.congr_fun (A.element_one ρ lin) x
  map_mul' g h := LinearEquiv.ext fun x => DFunLike.congr_fun (A.element_mul ρ lin g h) x

theorem extended_unique (α β : G →* (Z ≃ₗ[C] Z)) (a : A.Extends ρ α) (b : A.Extends ρ β) :
    α = β := by
  apply MonoidHom.ext
  intro g
  have t : (α g).toLinearMap = (β g).toLinearMap :=
    A.agree (fun x => (a g x).trans (b g x).symm)
  exact LinearEquiv.ext fun x => DFunLike.congr_fun t x

end ScalarChart

def AbsolutelyIrreducible (K : Type v) [Field K] [Module K V] (ρ : G →* AddAut V) : Prop :=
  ∀ (C Z : Type w) [Field C] [Algebra K C] [AddCommGroup Z] [Module C Z]
    (A : ScalarChart K V C Z), ∃ α : G →* (Z ≃ₗ[C] Z),
      A.Extends ρ α ∧ IrreducibleOver C (additive α)

theorem Dense.absolute {ρ : G →* AddAut V} (d : Dense ρ K)
    (lin : ∀ g (c : K) x, ρ g (c • x) = c • ρ g x) :
    AbsolutelyIrreducible.{u,v,w} K ρ := by
  intro C Z _ _ _ _ A
  have e : A.Extends ρ (A.extended ρ lin) := A.element_incl ρ lin
  exact ⟨_,e,A.absolute e d⟩

end QIso.Supplement
