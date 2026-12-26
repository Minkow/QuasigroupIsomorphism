import Supplement.Recognition.LinearPoints

/-!
# The same quotient acting on covector lines

The contragredient transports the derived group onto the derived
group of the dual. The scalar kernel descends on both sides.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite V]

theorem dual_finite (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Dual K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  exact Finite.of_equiv V (LinearEquiv.ofFinrankEq V (Dual K V)
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm).toEquiv

theorem contra_bijective :
    Function.Bijective (contragredient (MonoidHom.id (V ≃ₗ[K] V))) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  let ρ := contragredient (MonoidHom.id (V ≃ₗ[K] V))
  have i : Function.Injective ρ := by
    intro g h e
    apply inv_injective
    apply LinearEquiv.ext
    intro x
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun a => a f x) e
  let l := LinearEquiv.ofFinrankEq V (Dual K V) (Subspace.dual_finrank_eq (K := K) (V := V)).symm
  let j (h : Dual K V ≃ₗ[K] Dual K V) := l.trans (h.trans l.symm)
  have t : Function.Injective j := by
    intro f g e
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := l.surjective y
    exact l.symm.injective (DFunLike.congr_fun e x)
  refine ⟨i,fun y => ?_⟩
  obtain ⟨x,h⟩ := Finite.surjective_of_injective (t.comp i) (j y)
  exact ⟨x,t h⟩

def contraSpecial (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Special K V ≃* Special K (Dual K V) :=
  let ρ := contragredient (MonoidHom.id (V ≃ₗ[K] V))
  have t : (Special K V).map ρ = Special K (Dual K V) := by
    rw [Special,Subgroup.map_commutator,Subgroup.map_top_of_surjective ρ contra_bijective.2]
  let f := (ρ.comp (Special K V).subtype).codRestrict (Special K (Dual K V))
    (fun g => t ▸ (Subgroup.mem_map_of_mem ρ g.property))
  MulEquiv.ofBijective f (by
    refine ⟨fun _ _ e => Subtype.ext (contra_bijective.1 (congrArg Subtype.val e)),fun g => ?_⟩
    have h := t.ge g.property
    obtain ⟨x,m,e⟩ := h
    exact ⟨⟨x,m⟩,Subtype.ext e⟩)

theorem contra_apply (g : Special K V) (f : Dual K V) (x : V) :
    (contraSpecial K V g).val f x = f (g.val.symm x) := rfl

variable {G : Type u} [Group G] (C : Cover (Special K V) G)

def dualCover : Cover (Special K (Dual K V)) G where
  π := C.π.comp (contraSpecial K V).symm.toMonoidHom
  onto := C.onto.comp (contraSpecial K V).symm.surjective
  scalar g h := by
    obtain ⟨k,rfl⟩ := (contraSpecial K V).surjective g
    change C.π ((contraSpecial K V).symm (contraSpecial K V k)) = 1 at h
    rw [MulEquiv.symm_apply_apply] at h
    obtain ⟨c,t⟩ := C.scalar k⁻¹ (by rw [map_inv,h,inv_one])
    refine ⟨c,fun f => LinearMap.ext fun x => ?_⟩
    rw [contra_apply]
    change f ((k⁻¹).val x) = c • f x
    rw [t,map_smul]

theorem dual_π (g : Special K V) : (dualCover C).π (contraSpecial K V g) = C.π g :=
  congrArg C.π ((contraSpecial K V).symm_apply_apply g)

end QIso.Supplement.Recognition
