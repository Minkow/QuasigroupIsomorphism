import Supplement.SmallBase

/-!
# Two scalar charts from an actual semilinear equivalence

Take the target V as common space. The first chart is the identity,
the second is the given additive bijection. The extended images
coincide already before quotienting by scalars.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
variable {T : Subgroup (W ≃ₗ[K] W)} {J : Subgroup (W ≃ₗ[K] W)}
  {f : G →* T} {e : W ≃+ V} {σ : K ≃+* D}

theorem chart [Finite W] (a : ∀ c x, e (c • x) = σ c • e x) :
    letI := σ.toRingHom.toAlgebra
    ∃ B : ScalarChart K W D V, ∀ x, B.incl x = e x := by
  letI := σ.toRingHom.toAlgebra
  letI : Module.Finite K W := Module.Finite.of_finite
  let b := (finBasis K W).equivFun
  let z := (e.symm.trans b.toAddEquiv).trans
    (AddEquiv.arrowCongr (Equiv.refl (Fin (finrank K W))) σ.toAddEquiv)
  have act (v : V) (i : Fin (finrank K W)) : z v i = σ (b (e.symm v) i) := rfl
  let l : V ≃ₗ[D] (Fin (finrank K W) → D) := {
    z with
    map_smul' := by
      intro d v
      obtain ⟨c,rfl⟩ := σ.surjective d
      obtain ⟨x,rfl⟩ := e.surjective v
      change z (σ c • e x) = σ c • z (e x)
      funext i
      rw [←a,act,Pi.smul_apply,act,e.symm_apply_apply,e.symm_apply_apply,
        map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul] }
  let B : ScalarChart K W D V := ⟨_,b,l⟩
  refine ⟨B,fun x => ?_⟩
  apply B.ext.injective
  funext i
  rw [B.coords]
  change σ (b x i) = σ (b (e.symm (e x)) i)
  rw [e.symm_apply_apply]

theorem comparison [Finite W] [Finite V] [Finite K] [CharP K p] [Finite D]
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (cl : Classical K W J) (eq : T = ⁅J,J⁆)
    (onto : Function.Surjective f) (a : ∀ c x, e (c • x) = σ c • e x)
    (hit : ∀ g x, e ((f g).val x) = ρ g (e x)) : ExtendedNatural p D ρ lin := by
  letI := σ.toRingHom.toAlgebra
  letI : Module.Finite D V := Module.Finite.of_finite
  let b := (finBasis D V).equivFun
  let A : ScalarChart D V D V := ⟨_,b,b⟩
  have id (v : V) : A.incl v = v := by
    apply A.ext.injective
    funext i
    rw [A.coords]
    rfl
  obtain ⟨B,h⟩ := chart a
  let α := A.extended ρ lin
  let β := B.extended (additive T.subtype) (fun g c x => map_smul g.val c x)
  have t (g : G) : α g = β (f g) := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    have l : α g (A.incl (e x)) = A.incl (ρ g (e x)) := A.element_incl _ _ _ _
    have r : β (f g) (B.incl x) = B.incl ((f g).val x) := B.element_incl _
      (fun s c w => map_smul s.val c w) (f g) x
    rw [id,id] at l
    rw [h,h,hit] at r
    exact l.trans r.symm
  have w : α.range = β.range := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      exact ⟨_,(t g).symm⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨g,rfl⟩ := onto s
    exact ⟨g,t g⟩
  refine ⟨K,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,T,⟨J,Or.inl cl,eq⟩,D,V,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,A,B,?_⟩
  exact congrArg (Subgroup.map (QuotientGroup.mk' (center (V ≃ₗ[D] V)))) w

end QIso.Supplement.PolarModel
