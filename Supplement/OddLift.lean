import Supplement.OddSymplectic
import Supplement.AbsoluteAction

/-!
# Lifting the full symplectic group in characteristic two

The isomorphism of groups is induced by the quotient map. The final
two lemmas distinguish the natural action on the quotient from the
reducible action on the original odd-dimensional space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OddForm
open Module Submodule Subgroup Sesqui
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] (O : OddForm K V)
  [Finite V] [Finite K]

theorem lifts (g : O.alternating.iso) :
    ∃! h : quadraticGroup K O.q, ∀ x, O.π (h.val x) = g.val (O.π x) := by
  obtain ⟨z,hz,nz⟩ := O.normalized
  let L := O.pick.comp (g.val.toLinearMap.comp O.π)
  have acts (x : V) : O.π (L x) = g.val (O.π x) := O.picked _
  have pres (x y : V) : O.B (L x) (L y) = O.B x y := by
    rw [←O.alternating_proj,acts,acts,g.property, O.alternating_proj]
  obtain ⟨f,t⟩ := O.correction L pres
  let H := L + (LinearMap.toSpanSingleton K V z).comp f
  have h (x : V) : H x = L x + f x • z := rfl
  have proj (x : V) : O.π (H x) = g.val (O.π x) := by
    rw [h,map_add,map_smul,hz,smul_zero,add_zero,acts]
  have q (x : V) : O.q (H x) = O.q x := by
    rw [h,O.polar,O.hom,t,nz,mul_one,O.swap,map_smul,(O.proj_zero z).mp hz,
      smul_zero,LinearMap.zero_apply,add_zero]
    abel
  have inj : Function.Injective H := by
    intro x y e
    apply O.unique
    · apply g.val.injective
      rw [←proj,←proj,e]
    rw [←q x,←q y,e]
  let u : V ≃ₗ[K] V := LinearEquiv.ofBijective H ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨⟨u,q⟩,proj,fun k hk => Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  exact O.unique _ _ ((hk x).trans (proj x).symm) ((k.property x).trans (q x).symm)

theorem onto : Function.Surjective O.project := by
  intro g
  obtain ⟨h,t,_⟩ := O.lifts g
  refine ⟨h,Subtype.ext (LinearEquiv.ext fun u => ?_)⟩
  obtain ⟨x,rfl⟩ := O.rad.mkQ_surjective u
  exact (O.action_proj h x).trans (t x)

def quotientEquiv : quadraticGroup K O.q ≃* O.alternating.iso :=
  MulEquiv.ofBijective O.project ⟨O.faithful,O.onto⟩

theorem image_derived :
    (_root_.commutator (quadraticGroup K O.q)).map (O.alternating.iso.subtype.comp O.project) =
      ⁅O.alternating.iso,O.alternating.iso⁆ := by
  unfold _root_.commutator
  rw [Subgroup.map_commutator,←MonoidHom.range_eq_map,MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr O.onto,←MonoidHom.range_eq_map,Subgroup.range_subtype]

omit [Finite K] in
theorem quotient_row : Row K O.space O.alternating.iso .symplectic :=
  .symplectic O.alternating (fun _ => rfl) (fun x => O.alt (O.pick x)) O.even

theorem dimension : finrank K O.space + 1 = finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨z,hz,nz⟩ := O.normalized
  have nn : z ≠ 0 := fun e => zero_ne_one (O.q_zero.symm.trans (e ▸ nz))
  have u : finrank K O.rad = 1 := by rw [O.radical_line hz nz,finrank_span_singleton nn]
  exact (congrArg (finrank K O.space + ·) u.symm).trans O.rad.finrank_quotient_add_finrank

theorem reducible (high : 1 < finrank K V) {T : Subgroup (V ≃ₗ[K] V)}
    (le : T ≤ quadraticGroup K O.q) : ¬ IrreducibleOver K (additive T.subtype) := by
  intro irr
  have st (g : T) (x : V) (hx : x ∈ O.rad) : additive T.subtype g x ∈ O.rad := by
    change g.val x ∈ O.rad
    rw [O.fixes ⟨g.val,le g.property⟩ x ((O.proj_zero _).mpr hx)]
    exact hx
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have size := O.rad.finrank_quotient_add_finrank
  have dim := O.dimension
  change finrank K O.space + finrank K O.rad = _ at size
  rcases irr O.rad st with z|f
  · have u : finrank K O.rad = 0 := by rw [z,finrank_bot]
    omega
  have u : finrank K O.rad = finrank K V := by rw [f,finrank_top]
  omega

end QIso.Supplement.OddForm
