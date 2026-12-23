import Quasigroup.LayerModuliBudget
import Quasigroup.AbelianSection

/-! An element of a section is killed both by the original common period and by the order of the section. The new exponent is their gcd, even for the trivial section. -/
set_option autoImplicit false
namespace QIso.LayerModuli
open Separation
universe u v
variable {P : Finset ℕ} {d : ℕ} (cap : Cap P d) (q : ℕ)
set_option maxHeartbeats 690000
open Shifts NormalSection Subgroup
variable {G : Type u} [Group G] [Finite G] {H N : Subgroup G} [H.Normal] [N.Normal]

omit [Finite G] [H.Normal] [N.Normal] in
theorem ratio (le : H ≤ N) :
    (H.subgroupOf N).index * Nat.card H = Nat.card N := by
  have r := (H.subgroupOf N).index_mul_card
  rwa [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv] at r

omit [N.Normal] [H.Normal] in
theorem quotient (le : H ≤ N) :
    Nat.card N / Nat.card H = Nat.card (Q H N) := by
  rw [←ratio le,Nat.mul_div_cancel _ Nat.card_pos,Subgroup.index_eq_card]

omit [N.Normal] [Finite G] in
include cap in
theorem lower (a : Abelian H N (common P d)) (order : q = Nat.card (Q H N)) :
    Abelian H N (period P d q) where
  le := a.le
  diff := a.diff
  power x := by
    let f := project H N
    have e : (f x)^q = 1 := by rw [order]; exact pow_card_eq_one'
    have r : (f x)^(common P d) = 1 := by
      rw [←map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (a.power x)
    have k := pow_gcd_eq_one (f x) e r
    rw [←map_pow] at k
    rw [period_eq cap]
    exact (QuotientGroup.eq_one_iff (N := H.subgroupOf N) (x ^ q.gcd (common P d))).mp k

end QIso.LayerModuli

