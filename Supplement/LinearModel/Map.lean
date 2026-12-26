import Supplement.LinearModel.Coordinates

/-!
# The additive intertwiner

The column relations are exactly the coordinate identities needed
for elementary matrices. Elementary generation then gives the full
special linear action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V}
attribute [local instance] BlockTest.Standard.naturalAction
open Finset

theorem extend (R : SpecialLinearGroup N K →* Ops V) (F : (N → K) → V)
    (roots : ∀ ⦃i j : N⦄ (ij : i ≠ j) (a : K) (w : N → K),
      F (move K ij a • w) = R (move K ij a) (F w)) :
    ∀ g w, F (g • w) = R g (F w) := by
  let H : Subgroup (SpecialLinearGroup N K) := {
    carrier := {g | ∀ w, F (g • w) = R g (F w)}
    one_mem' := fun w => by rw [one_smul,map_one]; rfl
    mul_mem' := by
      intro g h a b w
      rw [MulAction.mul_smul,map_mul,a _,b _]; rfl
    inv_mem' := by
      intro g h w
      have m : F w = R g (F (g⁻¹ • w)) := (congrArg F (smul_inv_smul g w)).symm.trans (h _)
      rw [m,←act_mul,←map_mul,inv_mul_cancel,map_one]; rfl }
  have top : H = ⊤ := generated (fun _ _ ij a => roots ij a)
  exact (Subgroup.eq_top_iff' H).mp top

namespace Column
variable {v : V} (x : Column R i v) (z : ParallelZero R)

def pack (z : ParallelZero R) (v : V) (ji : j ≠ i) : (N → K) →+ V :=
  AddMonoidHom.mk' (fun w => ∑ k, coord R v ji k (w k)) (by
    intro w u
    simp only [Pi.add_apply,plus z,Finset.sum_add_distrib])

theorem pack_apply (ji : j ≠ i) (w : N → K) :
    pack z v ji w = ∑ k, coord R v ji k (w k) := rfl

theorem single (ji : j ≠ i) (k : N) (a : K) :
    pack z v ji (Pi.single k a) = coord R v ji k a := by
  rw [pack_apply,sum_eq_single_of_mem k (mem_univ _),Pi.single_eq_same]
  intro t _ n
  rw [Pi.single_eq_of_ne n]
  exact add_eq_left.mp ((plus (v := v) z ji t 0 0).symm.trans (by rw [zero_add]))

include x
theorem intertwine (h : 5 ≤ Fintype.card N) (ji : j ≠ i) :
    ∀ g w, pack z v ji (g • w) = R g (pack z v ji w) := by
  apply extend
  intro r s rs a w
  have m : dx R rs a (pack z v ji w) = coord R v ji r (a*w s) := by
    rw [pack_apply,map_sum,sum_eq_single_of_mem s (mem_univ _),x.act z h ji rs]
    intro t _ n
    exact (x.position z ji t _) rs n.symm _
  rw [Special.action,map_add,single,←m,dx_eval]
  abel

end Column
end QIso.Supplement.LinearModel
