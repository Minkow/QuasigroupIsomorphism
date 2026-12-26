import Supplement.PolarModel.Scalar
import Supplement.PolarModel.Charts

/-!
# Large representations of a polar central quotient

The result respects the specified isomorphism of central quotients.
The characteristic, the isomorphism of fields, and the equivalence
of the actions are conclusions. The marked case is included.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}

variable [Finite G] [Finite D] [Finite V] [Nontrivial V] [Finite K] [Finite W]
  (p : ℕ) [Fact p.Prime] [CharP D p]

theorem large_polar (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (hi : 35 < finrank K W) (big : Nat.card V ^ 19 < Nat.card G)
    (a : (G ⧸ center G) ≃* Projectivization (fullGroup O)) :
    CharP K p ∧ ∃ (f : G ≃* Recognition.Derived O) (e : W ≃+ V) (σ : K ≃+* D),
      (∀ g, a (QuotientGroup.mk' (center G) g) = project O (f g)) ∧
      (∀ g x, e ((f g).val x) = ρ g (e x)) ∧ ∀ c x, e (c • x) = σ c • e x := by
  haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_lt (pow_pos Nat.card_pos 19) big)
  have c := projection p faith d a
  obtain ⟨cp,r,h,z⟩ := restriction (D := D) c q hi faith (order faith d big a)
  obtain ⟨f,e,t,m,w,k⟩ := natural faith d h z
  obtain ⟨σ,b⟩ := scalar_field d lin w k
  have i : Function.Injective f := by
    intro g l eq
    apply faith
    apply AddEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [←w,←w,eq]
  exact ⟨cp,MulEquiv.ofBijective f ⟨i,t⟩,e,σ,m,w,b⟩

theorem extended (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (cl : Classical K W (fullGroup O)) (hi : 35 < finrank K W)
    (big : Nat.card V ^ 19 < Nat.card G)
    (a : (G ⧸ center G) ≃* Projectivization (fullGroup O)) : ExtendedNatural p D ρ lin := by
  obtain ⟨cp,f,e,σ,_,w,b⟩ := large_polar p q faith lin d hi big a
  exact comparison (f := f.toMonoidHom) lin cl rfl f.surjective b w

end QIso.Supplement.PolarModel
