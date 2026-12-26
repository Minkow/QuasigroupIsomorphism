import Supplement.Alternating.Conclusion
import Supplement.Alternating.Identification
import Supplement.LinearModel.Conclusion

/-!
# The representation input after the alternating and linear cases

Both calls supply a dense action and the same strict order bound.
On the remaining simple quotients only comparison over a common
extension field is required.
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
special linear cases have independent proofs above the order threshold. -/
def RepresentationInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V),
    Quasi G → Function.Injective ρ → ∀ lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x,
    Dense ρ D → 35 < finrank D V → Nat.card V ^ 19 < Nat.card G →
    (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) → ¬ LinearImage (G ⧸ center G) →
    ExtendedNatural p D ρ lin

theorem NonalternatingInput.restrict {p : ℕ} (h : NonalternatingInput.{v} p) :
    RepresentationInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q mono lin d dim order other _
  exact h G D V ρ q mono lin (d.absolute lin) dim order other

theorem large_alternatives {p : ℕ} [Fact p.Prime] (classify : RepresentationInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Quasi G) (mono : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin := by
  by_cases alt : ∃ l, Factors.Alternating (G ⧸ center G) l
  · obtain ⟨l,a⟩ := alt
    exact Or.inl (Alternating.large_deleted q mono lin d dim order a).2
  by_cases src : LinearImage (G ⧸ center G)
  · exact Or.inr (LinearModel.extended p q mono lin d dim order src)
  exact Or.inr (classify G D V ρ q mono lin d dim order (fun l a => alt ⟨l,a⟩) src)

end QIso.Supplement
