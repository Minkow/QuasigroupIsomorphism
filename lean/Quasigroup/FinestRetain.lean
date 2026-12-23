import Quasigroup.FinestRealized
import Quasigroup.CutKeepFee

/-! After paying for the short ranks on the representative modules, enough credit remains to pass to split parts independently. All maps are surjections and kernels are soluble. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut
namespace QuasiCut
variable (A : QuasiCut G p d l)
variable (room : needed c d ≤ l^2)

def tall := Finset.univ.filter fun i => l ≤ (A.model room i).rank

theorem height (j : A.tall room) : l ≤ (A.model room j.val).rank :=
  (Finset.mem_filter.mp j.property).2

theorem discard (b : ℕ) (i : A.I) (m : i ∉ A.tall room) :
    Nat.card (A.R i) ≤ p^((l+b)*(A.Q i).a) := by
  have t : (A.model room i).rank < l := lt_of_not_ge
    (fun h => m (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  refine (A.model room i).price.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_)
  rw [mul_comm (A.Q i).a]
  exact Nat.mul_le_mul_right _ (t.le.trans (Nat.le_add_right _ _))

def large : Cut.Section G (∀ j : A.tall room, A.R j.val) :=
  A.all.thenCut (Cut.Section.keep (fun i => ↥(A.R i)) (A.tall room))

theorem credit [Finite G] (b : ℕ) : (A.large room).domain.index *
    p^((l+b) * ∑ j : A.tall room, (A.Q j.val).a) ≤ p^((costLog d + (l+6+b))*d) := by
  rw [large,Cut.Section.multiply,A.price_all,mul_assoc]
  exact (Nat.mul_le_mul_left _ (Cut.Section.keep_fee (fun i => ↥(A.R i)) (A.tall room)
    (fun i => (A.Q i).a) (l+b) (A.discard room b))).trans (A.reserve b)

theorem large_price [Finite G] : (A.large room).domain.index ≤ p^((costLog d + (l+6))*d) :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Fact.out : p.Prime).pos)).trans (A.credit room 0)

theorem tall_volume : ∑ j : A.tall room, (A.Q j.val).a ≤ d := by
  rw [←Finset.sum_subtype (A.tall room) (fun i => Iff.rfl) (fun j => (A.Q j).a)]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans A.size

end QuasiCut

end QIso.Finest

