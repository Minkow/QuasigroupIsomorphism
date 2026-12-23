import Quasigroup.CliffordCombine
import Quasigroup.CutPull
import Quasigroup.CutIntrinsic

/-! Take entire joint images for repeated simple quotients. The restriction is to an intrinsic characteristic subgroup, with no extra central quotient and no additional charge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {W : Type v} [Group W] {I : Type t}

namespace Family
variable [Finite W] [Fintype I] (F : Family.{u,v,t} W I p)
  (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,v,v} p c)

variable {J : Finset I} (e : Cut.Choice (Cut.read (F.table vol room law)) J)
  {Y : J → Type v} [∀ i, Group (Y i)]
  (A : ∀ j : J, Cut.Section (retained (F.Q j.val) (p^(l^2))) (Y j))
  (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker)

abbrev large (W : Type v) [Group W] (p l : ℕ) :=
  residual (p^(l^2)) (⊤ : Subgroup W)

def cover (i : I) : Type (max v t) := Cut.Bundle (Cut.read (F.table vol room law)) i

instance coverGroup (i : I) : Group (F.cover vol room law i) :=
  inferInstanceAs (Group (Cut.Bundle (Cut.read (F.table vol room law)) i))

def direct (e : Cut.Choice (Cut.read (F.table vol room law)) J) :
    large W p l ≃* ∀ j : J, F.cover vol room law j.val :=
  (Cut.residualEquiv (F.permutation vol room)).trans
    (Cut.intrinsic _ (F.separates vol room law) e)

include e in
theorem quasisimple (j : J) : Quasi (F.cover vol room law j.val) :=
  Cut.genuine _ e j

def evalMap (j : J) : F.cover vol room law j.val →*
    retained (F.Q j.val) (p^(l^2)) :=
  Cut.evaluate (Cut.read (F.table vol room law)) j.val j.val rfl

theorem eval_onto (j : J) : Function.Surjective (F.evalMap vol room law j) :=
  Cut.evaluate_full _ (Cut.read_sur (F.table vol room law)) j.val j.val rfl

theorem eval_center (j : J) :
    (F.evalMap vol room law j).ker ≤ center (F.cover vol room law j.val) := by
  have h := Cut.evaluation_center _ (Cut.read_sur (F.table vol room law))
    j.val j.val rfl
  exact (ker_le_comap (Cut.evaluate _ j.val j.val rfl) _).trans h.le

include F vol room law in
theorem price_exact : (large W p l).index ≤ p^((costLog d+(l+6))*d) := by
  rw [large,Cut.kernel_cost (F.permutation vol room),mul_comm,add_mul,pow_add]
  apply Nat.mul_le_mul (F.fee vol)
  apply le_trans (Cut.repeated _ (F.separates vol room law)
    (b := fun i => (l+6)*(F.Q i).a) (p := p)
    (fun i => (F.table_paid vol room law i).bound (Fact.out : p.Prime).pos))
  rw [←Finset.mul_sum]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ vol)

def liftClass (e : Cut.Choice (Cut.read (F.table vol room law)) J)
    (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker) :
    Cut.Section G (∀ j : J, F.cover vol room law j.val) :=
  Cut.pulled f (large W p l) (F.direct vol room law e) onto ok

include e onto ok in
theorem lift_cost : (F.liftClass vol room law e f onto ok).domain.index ≤
    p^((costLog d+(l+6))*d) :=
  (Cut.pulled_price _ _ _ _ _).le.trans (F.price_exact vol room law)

include e onto ok in
theorem kernel_exact :
    let T := F.liftClass vol room law e f onto ok
    Subgroup.map T.domain.subtype (MonoidHom.ker T.map) = f.ker :=
  Cut.pull_image f _ (F.direct vol room law e)

end Family

end QIso.Clifford

