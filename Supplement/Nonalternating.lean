import Supplement.Alternating.Conclusion
import Supplement.Alternating.Identification
import Supplement.LinearModel.Conclusion
import Supplement.PolarModel.Conclusion
import Supplement.Residual

/-!
# The representation input outside the proved infinite families

The family reductions use a faithful dense action and a strict
order bound. The argument on other quotients is supplied locally
so that the caller can exploit additional order information.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v

/-- Previous hypothesis, retained for the implication below. -/
def NonalternatingInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V),
    Quasi G → Function.Injective ρ → ∀ lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x,
    AbsolutelyIrreducible.{v,v,v} D ρ → 35 < finrank D V →
    Nat.card V ^ 19 < Nat.card G → (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) →
    ExtendedNatural p D ρ lin

/-- Compatibility with the small-base alternative in the preceding version. -/
theorem SmallBaseInput.restrict {p : ℕ} (h : SmallBaseInput.{v} p) :
    NonalternatingInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q mono lin irr dim order other
  rcases h G D V ρ q mono lin irr dim with ⟨k,l,b⟩|s|m
  · exact (order.not_ge ((base_bound b).trans (Nat.pow_le_pow_right Nat.card_pos (by omega)))).elim
  · obtain ⟨n,t⟩ := s.alternating q mono dim
    exact (other n t).elim
  exact m

/-- The prime algebra is dense in both applications. The alternating and
special linear cases, and the classical models of dimension greater
than 35, have independent proofs above the order threshold. -/
def RepresentationInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V),
    Quasi G → Function.Injective ρ → ∀ lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x,
    Dense ρ D → 35 < finrank D V → Nat.card V ^ 19 < Nat.card G →
    (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) → ¬ LinearImage (G ⧸ center G) →
    ¬ LargeClassical (G ⧸ center G) → ExtendedNatural p D ρ lin

theorem NonalternatingInput.restrict {p : ℕ} (h : NonalternatingInput.{v} p) :
    RepresentationInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q mono lin d dim order other _ _
  exact h G D V ρ q mono lin (d.absolute lin) dim order other

theorem LargeClassical.representation {p : ℕ} [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (c : LargeClassical (G ⧸ center G)) (q : Quasi G) (mono : Function.Injective ρ)
    (lin : ∀ g (a : D) x, ρ g (a • x) = a • ρ g x) (d : Dense ρ D)
    (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    ExtendedNatural p D ρ lin := by
  obtain ⟨K,W,_,_,_,_,_,J,t,hi,⟨e⟩⟩ := c
  letI : FiniteDimensional K W := Module.Finite.of_finite
  letI : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank K W by omega)
  rcases t.presentation with z|⟨O,z⟩
  · subst J
    have h := LinearImage.model (by omega : 5 ≤ finrank K W)
    exact LinearModel.extended p q mono lin d dim order
      (h.image e.symm.toMonoidHom e.symm.surjective)
  subst J
  exact PolarModel.extended p q mono lin d t hi order e

theorem alternatives_of {p : ℕ} [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Quasi G) (mono : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (other : (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) → ¬ LinearImage (G ⧸ center G) →
      ¬ LargeClassical (G ⧸ center G) → ExtendedNatural p D ρ lin) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin := by
  by_cases alt : ∃ l, Factors.Alternating (G ⧸ center G) l
  · obtain ⟨l,a⟩ := alt
    exact Or.inl (Alternating.large_deleted q mono lin d dim order a).2
  by_cases src : LinearImage (G ⧸ center G)
  · exact Or.inr (LinearModel.extended p q mono lin d dim order src)
  by_cases cl : LargeClassical (G ⧸ center G)
  · exact Or.inr (cl.representation q mono lin d dim order)
  exact Or.inr (other (fun l a => alt ⟨l,a⟩) src cl)

theorem large_alternatives {p : ℕ} [Fact p.Prime] (classify : RepresentationInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Quasi G) (mono : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin :=
  alternatives_of q mono lin d dim order (classify G D V ρ q mono lin d dim order)

end QIso.Supplement
