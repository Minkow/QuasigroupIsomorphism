import Quasigroup.SliceLiftGraph

/-! Produce the covers inside the residual group itself. Quotient each perfect preimage only by its commutator with its local soluble kernel. No order bound on a Schur multiplier is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000
open Extension
structure Chart (π : G →* ∀ i, C i) (pn : ι → ℕ) (a b : ℕ) : Prop where
  full : Function.Surjective π
  perfect : ∀ i, Perfect (⊤ : Subgroup (C i))
  primes : ∀ i, (pn i).Prime
  mass : Nat.card G ≤ 2^a
  tests : ∀ i, Tests (C i) (pn i) a b

abbrev localRead (π : G →* ∀ i, C i) (a : ℕ) (i : ι) := read π (component π a) i
abbrev roof (π : G →* ∀ i, C i) (a : ℕ) (i : ι) := centralMap (localRead π a i)

namespace Chart
variable [Finite G] (v : Chart π pn a b)
include v

theorem axis_perfect (i : ι) : Perfect (component π a i) :=
  stable (Separation.axis π i) ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
    (v.mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem central_perfect (i : ι) : Perfect (⊤ : Subgroup (middle (localRead π a i))) :=
  perfect_quotient (Cover.internal (v.axis_perfect i)) _

omit [Finite G] in
theorem onto_roof (i : ι) : Function.Surjective (roof π a i) :=
  lifted_full (onto (components v.full v.perfect a) i) (below _)

theorem inner_prime [IsSolvable π.ker] (i : ι) :
    IsPGroup (pn i) (QuotientGroup.mk' (part (localRead π a i))).ker := by
  haveI : Fact (pn i).Prime := ⟨v.primes i⟩
  have c := components v.full v.perfect a
  haveI : IsSolvable (localRead π a i).ker :=
    solvable_of_solvable_injective (InnerLayer.inject c i)
  have low := ((Nat.card_le_card_of_injective _ (InnerLayer.inject c i)).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans v.mass
  rw [QuotientGroup.ker_mk']
  exact (local_bound (v.tests i) (Cover.internal (v.axis_perfect i)) _ (onto c i) low).1

theorem atlas [Fintype ι] [IsSolvable π.ker] : Atlas π (roof π a) pn a b := by
  refine ⟨v.full,v.onto_roof,v.central_perfect,v.primes,fun i =>
    v.tests i _ (v.onto_roof i) (v.central_perfect i) (central _),fun i => ?_⟩
  exact kernel_inherits (z := roof π a) (n := a) v.full v.central_perfect
    (QuotientGroup.mk' (part (localRead π a i))) (fun _ => rfl) (central _) (v.inner_prime i)

end Chart

end QIso.SliceLift

