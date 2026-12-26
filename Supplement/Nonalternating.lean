import Supplement.Alternating.Conclusion
import Supplement.Alternating.Identification

/-!
# The representation input after the alternating case

The bound on the order is known at both call sites. The only remaining
classification assertion concerns nonalternating simple quotients. Its
conclusion requires comparison over a common extension field only.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v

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

theorem large_alternatives {p : ℕ} (classify : NonalternatingInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Quasi G) (mono : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin := by
  by_cases alt : ∃ l, Factors.Alternating (G ⧸ center G) l
  · obtain ⟨l,a⟩ := alt
    exact Or.inl (Alternating.large_deleted q mono lin d dim order a).2
  exact Or.inr (classify G D V ρ q mono lin (d.absolute lin) dim order
    (fun l a => alt ⟨l,a⟩))

end QIso.Supplement
