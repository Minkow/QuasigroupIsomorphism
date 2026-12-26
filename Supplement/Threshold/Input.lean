import Supplement.PolarIndex.Reduction
import Supplement.RepresentationOrder
import Quasigroup.PrimeBridgePull

/-!
# Residual automorphism bound

The quantitative hypothesis excludes every classical model and
requires failure of the intrinsic test. It follows from the previous
group-order input and two-generation.
A sufficient alternative concerns only abstract simple groups, with
no quantifiers over representations or fields.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal

def AutOrderInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V)
    (q : Quasi G), Function.Injective ρ → (∀ g (c : D) x, ρ g (c • x) = c • ρ g x) →
    Dense ρ D → 40 ≤ finrank D V → (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) →
    ¬ ClassicalFrom 0 (G ⧸ center G) →
    (letI := q.simple; ¬ Threshold.Test (G ⧸ center G)) →
    Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ ≤ Nat.card V ^ 40

def SimpleOrderInput : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ n, ¬ Factors.Alternating T n) → ¬ ClassicalFrom 0 T → Threshold.Test T

theorem SimpleOrderInput.bound (a : SimpleOrderInput.{v}) (p : ℕ) : AutOrderInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q _ _ _ _ alt cl t
  letI := q.simple
  exact (t (a _ (Factors.PrimeBridge.nonabelian q) alt cl)).elim

theorem LinearOrderInput.aut {p : ℕ} (a : LinearOrderInput.{v} p) (two : Factors.PairGeneration.{v}) :
    AutOrderInput.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q inj lin d dim alt cl t
  letI := q.simple
  have na := Factors.PrimeBridge.nonabelian q
  have sl : ¬ SLImage (G ⧸ center G) := fun l => cl (l.classical na)
  have old : ¬ OrderTest (G ⧸ center G) :=
    fun e => t ((Threshold.square_of_order e).test two na)
  have big : ¬ LargeClassical (G ⧸ center G) :=
    fun c => cl (ClassicalFrom.weaken c (by decide))
  have b := a G D V ρ q inj lin d (by omega) alt sl big old
  have c := (Index.aut_two two na).trans (Nat.pow_le_pow_left
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center G))).trans b) 2)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have u := Nat.card_le_card_of_injective _ (smul_left_injective D n)
  rw [Nat.card_units]
  have l := Nat.mul_le_mul c ((Nat.sub_le (Nat.card D) 1).trans u)
  rw [←pow_mul,←pow_succ] at l
  exact l.trans (Nat.pow_le_pow_right Nat.card_pos (by decide : 19*2+1 ≤ 40))

end QIso.Supplement
