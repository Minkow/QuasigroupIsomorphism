import Supplement.Normalizer.NaturalBound
import Supplement.SmallBase

/-!
# Descending the linear normalizer count

The comparison between the two spaces is only additive. Each scalar
on the natural module commutes with the group, so its transport is
a scalar over the density field. This is enough to pull back a linear
implementer. There is no need to identify the fields beforehand.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Implementer
open Module Subgroup
universe v
variable {G V D K W : Type v} [Group G] [AddCommGroup V] [Nontrivial V]
  [Field D] [Module D V] [Field K] [AddCommGroup W] [Module K W]
  {ρ : G →* AddAut V} {T : Subgroup (W ≃ₗ[K] W)}
  (φ : G →* T) (e : W ≃+ V)
  (hit : ∀ g x, e ((φ g).val x) = ρ g (e x)) (d : Dense ρ D)

include hit d in
theorem transported_scalar (c : K) : ∃ b : D, ∀ x : W, e (c • x) = b • e x := by
  let a := e.toAddMonoidHom.comp ((c • AddMonoidHom.id W).comp e.symm.toAddMonoidHom)
  have comm (g : G) (x : V) : a (ρ g x) = ρ g (a x) := by
    obtain ⟨x,rfl⟩ := e.surjective x
    change e (c • e.symm (ρ g (e x))) = ρ g (e (c • e.symm (e x)))
    rw [←hit,e.symm_apply_apply,e.symm_apply_apply,←map_smul,hit]
  obtain ⟨b,t⟩ := scalar d a comm
  refine ⟨b,fun x => ?_⟩
  have h := t (e x)
  change e (c • e.symm (e x)) = _ at h
  rwa [e.symm_apply_apply] at h

include hit d in
theorem pullback (onto : Function.Surjective φ) (f : Linear ρ D) :
    ∃ t : Carriers T, ∀ x, e (t.val x) = f.val (e x) := by
  let t := (e.trans f.val.toAddEquiv).trans e.symm
  have action (x : W) : e (t x) = f.val (e x) := e.apply_symm_apply _
  have lin (c : K) (x : W) : t (c • x) = c • t x := by
    obtain ⟨b,h⟩ := transported_scalar φ e hit d c
    apply e.injective
    rw [action,h,h,map_smul,action]
  let u : W ≃ₗ[K] W := { t with map_smul' := lin }
  refine ⟨⟨u,?_⟩,action⟩
  obtain ⟨σ,l⟩ := f.property
  intro g
  obtain ⟨g,rfl⟩ := onto g
  refine ⟨φ (σ g),fun x => ?_⟩
  apply e.injective
  change e (t ((φ g).val x)) = e ((φ (σ g)).val (t x))
  rw [action,hit,hit,action]
  exact l g (e x)

omit [Nontrivial V] in
include hit d in
theorem transported_spans : Spans T := by
  intro H s z hz nz y
  have st (g : G) : ∀ x ∈ H.map e.toAddMonoidHom, ρ g x ∈ H.map e.toAddMonoidHom := by
    rintro _ ⟨x,m,rfl⟩
    exact ⟨_,s _ (φ g).property _ m,hit g x⟩
  have ne : e z ≠ 0 := fun t => nz (e.injective (t.trans (map_zero e).symm))
  obtain ⟨y',m,h⟩ := d.spans _ st (x := e z) ⟨z,hz,rfl⟩ ne (e y)
  exact (show y' = y from e.injective h) ▸ m

include hit d in
theorem transported_bound [Finite G] [Finite K] [Finite W] [Nontrivial W]
    (onto : Function.Surjective φ) (n : Natural T) (hi : 35 < finrank K W)
    (move : ∃ g x, ρ g x ≠ x) :
    Nat.card (Linear ρ D) ≤ Nat.card V ^ 2 * Nat.card G := by
  letI := finiteLinear K W
  have mv : Moves T := by
    obtain ⟨g,x,h⟩ := move
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨φ g,y,fun t => h ((hit g y).symm.trans (congrArg e t))⟩
  choose j hj using pullback φ e hit d onto
  have inj : Function.Injective j := by
    intro f h eq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [←hj,←hj,eq]
  refine ((Nat.card_le_card_of_injective _ inj).trans
    (natural_bound n hi (transported_spans φ e hit d) mv)).trans ?_
  rw [Nat.card_congr e.toEquiv]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ onto)

end QIso.Supplement.Implementer
