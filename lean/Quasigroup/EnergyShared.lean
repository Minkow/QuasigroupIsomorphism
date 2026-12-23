import Quasigroup.EnergyPopular

/-! A double count of bad pairs in a neighborhood. Thresholds are absolute real counts, so rounding creates no hidden loss. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A]
  (S T : Finset A) (τ : ℝ)

def linked (x y : A) := x+y ∈ T
def bridge (u v : A) := S.filter fun y => linked T y u ∧ linked T y v
def bad (u v : A) := num (bridge S T u v) < τ

def partners (y u : A) := (nextTo S T y).filter (bad S T τ u)
def loss (y : A) := ∑ u ∈ nextTo S T y, num (partners S T τ y u)

theorem bridge_flip (u v : A) : bridge S T u v = bridge S T v u := by
  ext; simp [bridge,and_comm]

theorem bad_flip (u v : A) : bad S T τ u v ↔ bad S T τ v u := by
  rw [bad,bad,bridge_flip]

theorem incident (y u : A) : u ∈ nextTo S T y ↔ u ∈ S ∧ linked T y u := mem_filter

theorem loss_eq (y : A) : loss S T τ y =
    ∑ u ∈ S, ∑ v ∈ S,
      tag (linked T y u ∧ linked T y v) * tag (bad S T τ u v) := by
  rw [loss,nextTo,sum_filter]
  apply sum_congr rfl
  intro u _
  rw [partners,num_sum,nextTo,sum_filter]
  by_cases a : linked T y u
  · rw [if_pos (show y+u ∈ T from a)]
    apply sum_congr rfl
    intro v _
    by_cases b : linked T y v
    · rw [if_pos (show y+v ∈ T from b)]
      simp [tag,a,b]
    rw [if_neg (show y+v ∉ T from b)]
    simp [tag,b]
  rw [if_neg (show y+u ∉ T from a)]
  simp [tag,a]

theorem loss_total (p : 0 ≤ τ) :
    ∑ y ∈ S, loss S T τ y ≤ num S^2 * τ := by
  simp_rw [loss_eq]
  rw [sum_comm,pow_two,mul_assoc]
  apply few
  intro u _
  rw [sum_comm]
  apply few
  intro v _
  rw [← sum_mul,← num_sum]
  by_cases e : bad S T τ u v
  · rw [show tag (bad S T τ u v) = 1 from if_pos e,mul_one]
    exact le_of_lt e
  rwa [show tag (bad S T τ u v) = 0 from if_neg e,mul_zero]

end QIso.Energy

