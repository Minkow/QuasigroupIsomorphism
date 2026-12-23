import Quasigroup.GridPanelSplit
import Quasigroup.PrimeCutsLevi
import Quasigroup.PrimeCutsAxis

/-! Every trimmed axis admits an aligned plan. Count the natural axis volume once, including the extension degree in both cases. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift Hyperbolic SignedPanel Parabolic
open Signed CentralOrbit Separation InnerLayer Extension
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r a b k : ℕ} [Fact p.Prime] [CharP K p]
    {G : Type u} [Group G] {W : Type u} [Group W] {π : W →* G}
attribute [local instance] Test.field Test.char
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 12100

open Trim PrimeCuts
variable {l : ℕ} {X : Type u} [AddCommGroup X] [Module K X] [Finite K] [Finite W]
    (large : 256*(b+1)^3 < a)

theorem trimmed (r : 43 ≤ l) (w : a^8 < 2^((l-14)/2)) (ratio : a*10 ≤ ((l-10)/8)^2*b)
    (S : Axes K X) (big : l ≤ Module.finrank K X)
    (π : W →* S.group) (sur : Function.Surjective π)
    (pf : Perfect (⊤ : Subgroup W)) (z : Central π.ker) :
    Nonempty (Plan π p a b (Nat.card (axis S).V) large) := by
  have many := S.deep (r.trans big)
  obtain ⟨u,h,_,_,v⟩ := S.sizes
  obtain ⟨m,d⟩ := u
  have test : a^8 < 2^(S.rank-2) := w.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have t : a*10 ≤ m^2*b := ratio.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  have vol : Nat.card K ^ S.rank ≤ Nat.card (axis S).V := by
    rw [axis_size]; exact Nat.pow_le_pow_right Nat.card_pos h
  cases S with
  | linear e => exact linear large vol d many test t sur pf z
  | split O std C => exact split_plan large vol d many test t (PrimeCuts.sign std) sur pf z

end QIso.GridPanel

