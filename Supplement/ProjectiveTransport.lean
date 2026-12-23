import Supplement.ProjectiveLines

/-!
# A prescribed isomorphism of central quotients

Matching two standard models gives an initial identification, with no control
over the induced map of central quotients. Its difference from the required
map is an automorphism of the source quotient. Only that automorphism
requires the semilinear or dual description.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Twins Subgroup Module BlockTest
universe u v w t i j
variable {A : Type u} [Group A] {B : Type v} [Group B]
    {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
    {W : Type i} [AddCommGroup W]

/-- An isomorphism of the full groups also identifies their centers. -/
theorem image_center (e : A ≃* B) : (center A).map e.toMonoidHom = center B := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    apply mem_center_iff.mpr
    intro b
    obtain ⟨x,rfl⟩ := e.surjective b
    exact (map_mul e x a).symm.trans
      ((congrArg e (mem_center_iff.mp ha x)).trans (map_mul e a x))
  intro b hb
  refine ⟨e.symm b,mem_center_iff.mpr fun a => e.injective ?_,e.apply_symm_apply b⟩
  rw [map_mul,map_mul,e.apply_symm_apply]
  exact mem_center_iff.mp hb (e a)

def centralQuotient (e : A ≃* B) : (A ⧸ center A) ≃* (B ⧸ center B) :=
  QuotientGroup.congr _ _ e (image_center e)

theorem source_change {ρ : A →* AddAut U} {σ : A →* AddAut V} {τ : B →* AddAut W}
    {α : (A ⧸ center A) ≃* (B ⧸ center B)}
    (e : U ≃+ V) (h : ∀ g x, e (ρ g x) = σ g (e x)) (m : Projective ρ τ α) :
    Projective σ τ α := by
  obtain ⟨u,t⟩ := m
  refine ⟨e.symm.trans u,fun g k hk => ?_⟩
  have v : across (e.symm.trans u) σ g = across u ρ g := by
    apply AddEquiv.ext
    intro x
    change u (e.symm (σ g (e (u.symm x)))) = u (ρ g (u.symm x))
    rw [←h,e.symm_apply_apply]
  rw [v]
  exact t _ _ hk

theorem target_change {ρ : A →* AddAut U} {σ : A →* AddAut V} {τ : B →* AddAut W}
    (α : (A ⧸ center A) ≃* (B ⧸ center B)) (θ : A ≃* B) (e : V ≃+ W)
    (h : ∀ a x, e (σ a x) = τ (θ a) (e x))
    (m : Projective ρ σ (α.trans (centralQuotient θ).symm)) :
    Projective ρ τ α := by
  obtain ⟨u,t⟩ := m
  refine ⟨u.trans e,fun a b ab g => ?_⟩
  obtain ⟨b,rfl⟩ := θ.surjective b
  obtain ⟨g,rfl⟩ := θ.surjective g
  have w : (α.trans (centralQuotient θ).symm) (QuotientGroup.mk a) =
      QuotientGroup.mk b := by
    apply (centralQuotient θ).injective
    rw [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
    exact ab
  let F := (σ b)⁻¹ * across u ρ a
  let H := (τ (θ b))⁻¹ * across (u.trans e) ρ a
  have inv (x : V) : (τ (θ b))⁻¹ (e x) = e ((σ b)⁻¹ x) := by
    simpa only [map_inv] using (h b⁻¹ x).symm
  have eq (x : V) : H (e x) = e (F x) := by
    change (τ (θ b))⁻¹ (e (u (ρ a (u.symm (e.symm (e x)))))) =
      e ((σ b)⁻¹ (u (ρ a (u.symm x))))
    rw [e.symm_apply_apply,inv]
  apply AddEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change H (τ (θ g) (e x)) = τ (θ g) (H (e x))
  rw [←h,eq,eq,←h]
  exact congrArg e (DFunLike.congr_fun (t a b w g).eq x)

/-- The two alternatives in the automorphism theorem, stated on lines
of a single natural action. The second action is over the matrix field. -/
def LineAutomorphisms {K : Type j} [Field K] [Module K V]
    (ρ : A →* (V ≃ₗ[K] V)) : Prop :=
  ∀ β : (A ⧸ center A) ≃* (A ⧸ center A),
    OnLines ρ ρ β ∨ OnLines (contragredient ρ) ρ β

/-- A choice of coordinates common to the two groups. There is no
prescribed map of projective groups in this definition. -/
def SameImage (ρ : A →* AddAut V) (τ : B →* AddAut W) : Prop :=
  ∃ (θ : A ≃* B) (e : V ≃+ W), ∀ a x, e (ρ a x) = τ (θ a) (e x)

theorem specified {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Finite V] [Nontrivial V]
    {K : Type j} [Field K] [Module K V]
    {ρ : A →* (V ≃ₗ[K] V)} {τ : B →* AddAut W}
    (common : SameImage (additive ρ) τ) (aut : LineAutomorphisms ρ)
    (α : (A ⧸ center A) ≃* (B ⧸ center B)) :
    Projective (additive ρ) τ α ∨ Projective (dualAction p (additive ρ)) τ α := by
  obtain ⟨θ,e,h⟩ := common
  rcases aut (α.trans (centralQuotient θ).symm) with d | d
  · exact Or.inl (target_change α θ e h d.projective)
  obtain ⟨f,hf⟩ := dual_coordinates (p := p) ρ
  exact Or.inr (target_change α θ e h (source_change f hf d.projective))

end QIso.Supplement
