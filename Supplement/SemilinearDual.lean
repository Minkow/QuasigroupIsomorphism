import Supplement.Coordinates

/-!
# Conjugation and contragredients under semilinear changes of coordinates

When a vector changes by a semilinear map with field part τ, its dual
changes by precomposition with the inverse followed by τ. This makes
the evaluation pairing semilinear even for a nontrivial field action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup
universe v
variable {K U V W G : Type v} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G]

namespace Coordinates
variable (C : Coordinates K V K W)

def ofLinear (b : V ≃ₗ[K] W) : Coordinates K V K W :=
  ⟨RingEquiv.refl K,b.toAddEquiv,fun c x => map_smul b c x⟩

def trans (A : Coordinates K U K V) (B : Coordinates K V K W) : Coordinates K U K W :=
  ⟨A.field.trans B.field,A.e.trans B.e,fun c x => by
    change B.e (A.e (c • x)) = B.field (A.field c) • B.e (A.e x)
    rw [A.scale,B.scale]⟩

def functional (f : Dual K V) : Dual K W where
  toFun y := C.field (f (C.e.symm y))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' c y := by
    change C.field (f (C.symm.e (c • y))) = c * C.field (f (C.symm.e y))
    rw [C.symm.scale,map_smul,smul_eq_mul,map_mul]
    rw [show C.field (C.symm.field c) = c from C.field.apply_symm_apply _]

def dual : Coordinates K (Dual K V) K (Dual K W) where
  field := C.field
  e := {
    toFun := C.functional
    invFun := C.symm.functional
    left_inv := fun f => by
      apply LinearMap.ext
      intro x
      change C.field.symm (C.field (f (C.e.symm (C.e x)))) = f x
      rw [C.e.symm_apply_apply,C.field.symm_apply_apply]
    right_inv := fun f => by
      apply LinearMap.ext
      intro x
      change C.field (C.field.symm (f (C.e (C.e.symm x)))) = f x
      rw [C.e.apply_symm_apply,C.field.apply_symm_apply]
    map_add' := fun f g => LinearMap.ext fun y => map_add C.field (f (C.e.symm y)) (g (C.e.symm y)) }
  scale c f := LinearMap.ext fun y => map_mul C.field c (f (C.e.symm y))

theorem evaluation (f : Dual K V) (x : V) :
    (C.dual.e f) (C.e x) = C.field (f x) := by
  change C.field (f (C.e.symm (C.e x))) = _
  rw [C.e.symm_apply_apply]

end Coordinates

/-- Equality of matrices for a suitable lift of each projective element.
No choice of lift is required to be multiplicative. -/
def Carries (ρ : G →* (U ≃ₗ[K] U)) (σ : G →* (V ≃ₗ[K] V))
    (α : MulAut (G ⧸ center G)) : Prop :=
  ∃ C : Coordinates K U K V, ∀ a : G, ∃ b : G,
    α (QuotientGroup.mk a) = QuotientGroup.mk b ∧ ∀ x, C.e (ρ a x) = σ b (C.e x)

namespace Carries
variable {ρ : G →* (U ≃ₗ[K] U)} {σ : G →* (V ≃ₗ[K] V)} {π : G →* (W ≃ₗ[K] W)}
  {α β : MulAut (G ⧸ center G)}

theorem id (ρ : G →* (U ≃ₗ[K] U)) : Carries ρ ρ 1 :=
  ⟨Coordinates.ofLinear (LinearEquiv.refl _ _),fun g => ⟨g,rfl,fun _ => rfl⟩⟩

theorem comp (h : Carries σ π β) (k : Carries ρ σ α) : Carries ρ π (β*α) := by
  obtain ⟨B,b⟩ := h
  obtain ⟨A,a⟩ := k
  refine ⟨A.trans B,fun g => ?_⟩
  obtain ⟨u,hu,gu⟩ := a g
  obtain ⟨v,hv,uv⟩ := b u
  refine ⟨v,by rw [MulAut.mul_apply,hu,hv],fun x => ?_⟩
  change B.e (A.e (ρ g x)) = π v (B.e (A.e x))
  rw [gu,uv]

theorem dual (h : Carries ρ σ α) :
    Carries (contragredient ρ) (contragredient σ) α := by
  obtain ⟨C,c⟩ := h
  refine ⟨C.dual,fun a => ?_⟩
  obtain ⟨b,ab,t⟩ := c a
  refine ⟨b,ab,fun f => LinearMap.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := C.e.surjective y
  have inv : σ b⁻¹ (C.e x) = C.e (ρ a⁻¹ x) := by
    rw [map_inv,map_inv]
    change (σ b).symm (C.e x) = C.e ((ρ a).symm x)
    apply (σ b).symm_apply_eq.mpr
    rw [←t,LinearEquiv.apply_symm_apply]
  change (C.dual.e (contragredient ρ a f)) (C.e x) = C.dual.e f (σ b⁻¹ (C.e x))
  rw [C.evaluation,inv,C.evaluation]
  rfl

theorem bidual [FiniteDimensional K U] (ρ : G →* (U ≃ₗ[K] U)) :
    Carries ρ (contragredient (contragredient ρ)) 1 := by
  refine ⟨Coordinates.ofLinear (evalEquiv K U),fun g => ⟨g,rfl,fun x => ?_⟩⟩
  apply LinearMap.ext
  intro f
  change f (ρ g x) = f (ρ (g⁻¹)⁻¹ x)
  rw [inv_inv]

end Carries
end QIso.Supplement
