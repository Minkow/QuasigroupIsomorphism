import Quasigroup.AxisStepsKill
import Quasigroup.InnerLayerJoin

/-! The stable derived term commutes with the original soluble kernel on every tested irreducible section. This assertion does not require the central kernel itself to be trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

open Separation Cross
variable {K H : Subgroup G} [Fact p.Prime] (tor : ∀ v : V, p • v = 0) (simpV : Simple G V)

open SliceLift
variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {pn : ι → ℕ} {a : ℕ} [Finite G] [IsSolvable π.ker] [Finite V]
    (v : Chart π pn a b) (off : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1120000
include tor simpV v off

theorem local_killed (i : ι) : ⁅component π a i,π.ker⁆ ≤ (additiveRep G V).ker := by
  by_cases ne : p ≠ pn i
  · exact (commutator_le_left _ _).trans (off i ne)
  have t : InnerLayer.Tests (C i) p a b := by rw [not_ne_iff.mp ne];exact v.tests i
  have low := (Nat.card_le_card_of_injective _ π.ker.subtype_injective).trans v.mass
  rw [InnerLayer.intersection (v.axis_perfect i)]
  exact kills tor simpV (InnerLayer.estimate (components v.full v.perfect a)
    i t (v.axis_perfect i) low).1

variable [Fintype ι]

theorem local_to_global : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker := by
  have eq := product_equals v.full v.perfect
    (v.mass.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
  rw [←eq]
  exact InnerLayer.join (local_killed tor simpV v off) Finset.univ

theorem on_module (x : finalPart G a) (y : π.ker) (w : V) :
    x • y • w = y • x • w := by
  have h := local_to_global tor simpV v off (commutator_mem_commutator x.property y.property)
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at h
  exact DFunLike.congr_fun (congrArg Units.val h) w

end QIso.AxisSteps

