import Quasigroup.IsolationRun
import Quasigroup.IsolationSweep

/-! An arbitrary correct Boolean membership test suffices to generate exactly the lists used by the color-transport program. The bound can be computed before taking the intersection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Short Schreier Glue Shifts Carry Wiring Wiring.Copies ExplicitPosition
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))
variable {A : Finset ℕ}
variable [Finite G] [Fintype I] [∀ i, Fintype (J i)]
   {B} {D : Board G} {m d n k w : ℕ} {X : Sigma J → Axis.{u}}
   {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
   {V : List Y} {S : List G}

namespace Run
variable (R : Run B A X D V S a b m d n k w)


variable {test : G → Bool} (ok : ∀ g, test g = true ↔ g ∈ joint B)
  {q : ℕ} (cap : (∏ i, (B i).cut.index) ≤ q)
include ok cap

theorem explicit_lists :
    sweep test S (Sims.member V m) q = R.split.lists := by
  have h : test = R.test := funext fun g => Bool.eq_iff_iff.mpr
    ((ok g).trans (R.test_iff g).symm)
  rw [h]
  exact sweep_eq R.generators R.test_iff (Sims.decides R.degree R.base) R.localData.result.cost cap

include R in
theorem explicit_cost :
    trialCost test S q ≤ (q+1)*(2*S.length*q*q) ∧
    (raw test S (tour test S q)).length ≤ 2*S.length*q :=
  sweep_cost R.generators ok (Sims.decides R.degree R.base)
    (R.localData.result.cost.trans cap) le_rfl

end Run

end QIso.Isolation

