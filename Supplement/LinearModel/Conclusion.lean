import Supplement.LinearModel.Transport

/-!
# The large linear case of the representation input

There is exact equality with the determinant-one group on the
given space. No extension of the matrix field is needed in this
case. Use two identical charts to supply the projective interface.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open _root_.Matrix (SpecialLinearGroup)
open Subgroup Module Moving
attribute [local instance] BlockTest.Standard.naturalAction
universe v
variable {K G D V : Type v} [Field K] [Group G] [Field D] [AddCommGroup V] [Module D V]
  {N : Type} [Fintype N] [DecidableEq N] {ρ : G →* AddAut V}
  {e : SpecialLinearGroup N K ≃* G} {F : (N → K) ≃+ V}

variable [Finite G] [Finite D] [Finite V] [Nontrivial V] (p : ℕ) [Fact p.Prime] [CharP D p]

include p in
theorem large_linear (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 35 < finrank D V) (big : Nat.card V ^ 19 < Nat.card G)
    (src : LinearImage (G ⧸ center G)) :
    (linear ρ lin).range = LinearEquiv.det.ker := by
  obtain ⟨L,_,_,n,h,π,t⟩ := lift_source q src
  haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_lt (pow_pos Nat.card_pos 19) big)
  obtain ⟨σ,F,w⟩ := natural p faith d t (by rwa [Fintype.card_fin]) dim big
  exact (image q d lin w).trans (special_derived (by omega))

omit [Finite G] [Nontrivial V] [Fact p.Prime] in
theorem extend_image (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    {J : Subgroup (V ≃ₗ[D] V)} (kind : MatrixModel J)
    (eq : (linear ρ lin).range = ⁅J,J⁆) : ExtendedNatural p D ρ lin := by
  letI : Module.Finite D V := Module.Finite.of_finite
  let B := (finBasis D V).equivFun
  let A : ScalarChart D V D V := ⟨_,B,B⟩
  have id (v : V) : A.incl v = v := by
    apply A.ext.injective
    funext i
    rw [A.coords]
    rfl
  let T := ⁅J,J⁆
  refine ⟨D,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,T,⟨J,kind,rfl⟩,D,V,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,A,A,?_⟩
  have a : A.extended ρ lin = linear ρ lin := by
    refine A.extended_unique ρ _ _ ?_ ?_
    · exact A.element_incl ρ lin
    intro g x
    rw [id,id]
    rfl
  have b : A.extended (additive T.subtype) (fun g c x => map_smul g.val c x) = T.subtype := by
    refine A.extended_unique (additive T.subtype) _ _ ?_ ?_
    · exact A.element_incl _ (fun g c x => map_smul g.val c x)
    intro g x
    rw [id,id]
    rfl
  rw [a,b,Subgroup.range_subtype,eq]
  exact Eq.refl _

theorem extended (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 35 < finrank D V) (big : Nat.card V ^ 19 < Nat.card G)
    (src : LinearImage (G ⧸ center G)) : ExtendedNatural p D ρ lin :=
  extend_image p lin (Or.inl Classical.linear)
    ((large_linear p q faith lin d dim big src).trans (special_derived (by omega)).symm)

end QIso.Supplement.LinearModel
