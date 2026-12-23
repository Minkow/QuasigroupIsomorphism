import Supplement.MatrixImage

/-!
# Transport of derived images

The comparison of full linear or isometry groups is independent of any
chosen automorphism of a projective group.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Twins Subgroup Module
universe u v w i
variable {A : Type u} [Group A] {B : Type v} [Group B]
    {V : Type w} [AddCommGroup V] {W : Type i} [AddCommGroup W]
    {ρ : A →* AddAut V} {σ : B →* AddAut W} {p : ℕ}

def forgetLinear (K : Type w) [Field K] (V : Type w) [AddCommGroup V] [Module K V] :
    (V ≃ₗ[K] V) →* AddAut V where
  toFun := LinearEquiv.toAddEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

def conjugate (e : V ≃+ W) : AddAut V →* AddAut W :=
  across e (MonoidHom.id _)

theorem conjugate_apply (e : V ≃+ W) (g : AddAut V) (x : V) :
    conjugate e g (e x) = e (g x) := by
  change e (g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem conjugate_injective (e : V ≃+ W) : Function.Injective (conjugate e) := by
  intro a b h
  apply AddEquiv.ext
  intro x
  apply e.injective
  rw [← conjugate_apply,← conjugate_apply,h]

def inCommon {K : Type w} [Field K] [Module K V] {L : Type i} [Field L] [Module L W]
    (J : Subgroup (V ≃ₗ[K] V)) (D : Subgroup (W ≃ₗ[L] W)) : Prop :=
  ∃ e : V ≃+ W, (J.map (forgetLinear K V)).map (conjugate e) = D.map (forgetLinear L W)

namespace MatrixImage

variable (M : MatrixImage p ρ)

include M in
theorem injective : Function.Injective ρ := by
  rw [← M.forget]
  intro a b h
  exact M.faithful (LinearEquiv.ext fun x => DFunLike.congr_fun h x)

theorem underlying :
    ρ.range = ⁅M.J.map (forgetLinear M.K V), M.J.map (forgetLinear M.K V)⁆ := by
  have eq : (forgetLinear M.K V).comp M.rep = ρ := M.forget
  refine (congrArg MonoidHom.range eq.symm).trans ?_
  rw [MonoidHom.range_comp,M.image,map_commutator]

def identify : A ≃* ↥⁅M.J,M.J⁆ :=
  (MonoidHom.ofInjective M.faithful).trans (MulEquiv.subgroupCongr M.image)

theorem identify_apply (a : A) : (M.identify a).val = M.rep a := rfl

theorem reindex {K : Type w} [Field K] [Module K V]
    {R : A →* (V ≃ₗ[K] V)} {S : B →* (V ≃ₗ[K] V)} (θ : A ≃* B)
    (eq : ∀ a, S (θ a) = R a) (aut : LineAutomorphisms S) : LineAutomorphisms R := by
  intro β
  let t := centralQuotient θ
  let γ := (t.symm.trans β).trans t
  have hit (a b : A) (ab : β (QuotientGroup.mk a) = QuotientGroup.mk b) :
      γ (QuotientGroup.mk (θ a)) = QuotientGroup.mk (θ b) := by
    change t (β (t.symm (t (QuotientGroup.mk a)))) = t (QuotientGroup.mk b)
    rw [t.symm_apply_apply,ab]
  rcases aut γ with ⟨τ,e,s,m⟩ | ⟨τ,e,s,m⟩
  · refine Or.inl ⟨τ,e,s,fun a b ab x => ?_⟩
    simpa only [eq] using m (θ a) (θ b) (hit a b ab) x
  refine Or.inr ⟨τ,e,s,fun a b ab x => ?_⟩
  have d : contragredient S (θ a) = contragredient R a := by
    change (S (θ a)⁻¹).dualMap = (R a⁻¹).dualMap
    rw [← map_inv,eq]
  simpa only [d,eq] using m (θ a) (θ b) (hit a b ab) x

theorem matched (N : MatrixImage p σ) (common : inCommon M.J N.J) :
    SameImage ρ σ := by
  obtain ⟨e,h⟩ := common
  let T := (conjugate e).comp ρ
  have inj : Function.Injective T := (conjugate_injective e).comp M.injective
  have eq : T.range = σ.range := by
    unfold T
    rw [MonoidHom.range_comp,
      M.underlying,map_commutator,h,←N.underlying]
  let θ := (MonoidHom.ofInjective inj).trans
    ((MulEquiv.subgroupCongr eq).trans (MonoidHom.ofInjective N.injective).symm)
  refine ⟨θ,e,fun a x => ?_⟩
  have g : σ (θ a) = T a :=
    MonoidHom.apply_ofInjective_symm N.injective
      ((MulEquiv.subgroupCongr eq) (MonoidHom.ofInjective inj a))
  rw [g]
  exact (conjugate_apply e (ρ a) x).symm

end MatrixImage
end QIso.Supplement
