import Supplement.Threshold.Input
import Supplement.PolarIndex.Reduction
import Supplement.Normalizer.Index

/-!
# One comparison for both the index and the constituent

The order tests rule out all remaining quotients under the new
hypothesis. The same comparison is then used for the transported
normalizer and for the additive embedding.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
variable {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D]
  [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
variable (p : ℕ) [Fact p.Prime] [CharP D p]

theorem choice (two : PairGeneration.{v}) (input : AutOrderInput.{v} p) (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 40 ≤ finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (strict : Nat.card V ^ 40 < Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin := by
  letI := q.simple
  apply alternatives_of q faith lin d (by omega) order
  intro alt sl cl
  have small : ¬ OrderTest (G ⧸ center G) :=
    fun l => order.not_ge (l.bound faith lin d (by omega))
  have allSL : ¬ SLImage (G ⧸ center G) := fun l => l.split.elim sl small
  have fail : ¬ Test (G ⧸ center G) :=
    fun t => strict.not_ge (Test.bound faith lin d dim t)
  have outside : ¬ ClassicalFrom 7 (G ⧸ center G) := by
    intro c
    exact (c.reduce two (PrimeBridge.nonabelian q)).elim allSL (fun z => z.elim cl fail)
  exact (strict.not_ge (input G D V ρ q faith lin d dim alt allSL outside fail)).elim

end Threshold
end QIso.Supplement
