import Quasigroup.LinearBlocks

/-!
# A single invariant subspace split

The kernel on both sides is abelian. The second image is normal in
the full quotient action. This proves the required inequality for
the smaller composition weight without assuming subgroup monotonicity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.Stable
open Subgroup
universe u
variable {E : Type u} [CommGroup E] {H : Subgroup (MulAut E)} {A : Subgroup E}
    (h : Stable H A)

include h in
theorem stable_map (g : H) : A.map g.val.toMonoidHom = A := by
  ext x
  rw [Subgroup.mem_map_equiv]
  refine ⟨fun hx => ?_,fun hx => h g⁻¹ x hx⟩
  simpa using h g _ hx

def subAction : H →* MulAut A where
  toFun g := {
    toFun x := ⟨g.val x.val,h g _ x.property⟩
    invFun x := ⟨g.val.symm x.val,h g⁻¹ _ x.property⟩
    left_inv x := Subtype.ext (g.val.symm_apply_apply x.val)
    right_inv x := Subtype.ext (g.val.apply_symm_apply x.val)
    map_mul' x y := Subtype.ext (map_mul g.val x.val y.val)
  }
  map_one' := rfl
  map_mul' _ _ := rfl

def quotAction : H →* MulAut (E ⧸ A) where
  toFun g := QuotientGroup.congr A A g.val (h.stable_map g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective A x
    rfl
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective A x
    rfl

theorem shift (g : H) (hg : g ∈ h.quotAction.ker) (x : E) :
    x⁻¹ * g.val x ∈ A := by
  have eq := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (QuotientGroup.mk' A x)
  exact QuotientGroup.eq.mp eq.symm

theorem fix (g : H) (hg : g ∈ h.subAction.ker) (x : E) (hx : x ∈ A) :
    g.val x = x :=
  congrArg (fun t : A => t.val) (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨x,hx⟩ : A))

theorem shear (g k : H) (hg : g ∈ h.subAction.ker) (hk : k ∈ h.quotAction.ker) (x : E) :
    g.val (k.val x) = g.val x * (x⁻¹ * k.val x) := by
  have e := h.fix g hg _ (h.shift k hk x)
  rw [map_mul,map_inv] at e
  rw [← e,mul_inv_cancel_left]

abbrev both := h.quotAction.comp h.subAction.ker.subtype

theorem abelian : IsSolvable h.both.ker := by
  apply isSolvable_of_comm
  intro g k
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  change g.val.val.val (k.val.val.val x) = k.val.val.val (g.val.val.val x)
  rw [h.shear _ _ g.val.property (show k.val.val ∈ h.quotAction.ker from k.property),
    h.shear _ _ k.val.property (show g.val.val ∈ h.quotAction.ker from g.property)]
  ac_rfl

include h in
theorem cost [Finite E] :
    indexMass H ≤ indexMass h.subAction.range + indexMass h.quotAction.range := by
  haveI := h.abelian
  rw [index_image h.subAction,index_image h.both,index_soluble h.both.ker,
    zero_add,add_comm]
  exact add_le_add le_rfl (Weight.projected index_positive h.quotAction _)

theorem split [Finite E] (A : Subgroup E) :
    bits E = bits A + bits (E ⧸ A) := by
  have h := bits_extension (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A)
  rwa [QuotientGroup.ker_mk'] at h

end QIso.Factors.Stable
