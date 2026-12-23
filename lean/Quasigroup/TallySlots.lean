import Quasigroup.FollowOrdinary

/-! A uniform bound on raw input lists. It is intentionally independent of the existence of an isomorphism and applies before any screening by the source budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry

def cap (n z : ℕ) := n^(coeff*z^3+2+z^6+z^12)

variable (b : Setup α n z s)
include b

theorem point_slots : tickets n z * n^2 ≤ cap n z := by
  rw [tickets,cap,← pow_add]
  exact Nat.pow_le_pow_right b.positive (by omega)

theorem square : n^2 ≤ cap n z :=
  (Nat.le_mul_of_pos_left _ b.slots).trans (point_slots b)

theorem probes : n^(z^12) ≤ cap n z :=
  Nat.pow_le_pow_right b.positive (Nat.le_add_left _ _)

theorem short (A : Finset H.Orbits) : 2^(H.short A).length ≤ n := by
  have e := H.strict_size (H.short_strict A)
  exact (Nat.le_mul_of_pos_right _ H.positive).trans
    (e.trans ((card_le_univ _).trans b.ambient))

theorem pair_slots (A B : Finset H.Orbits) : pairCount n z H A B ≤ cap n z := by
  unfold pairCount pairSlots
  apply (Nat.mul_le_mul_left _ (show (2^(z^6))^(H.short (A ∪ B)).length ≤ n^(z^6) from ?_)).trans
  · rw [tickets,cap,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right b.positive (Nat.le_add_right _ _)
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (short b _) _

theorem chart_slots (V : View (pos H (p::L)) Q)
    (c : ReadyFor (H.scope p.mark) V.localStage z) :
    (V.pool z).card ≤ tickets n z :=
  ZScale.pool_bound (G := c.data) V.localTarget b.ready ((V.stage.local_card V.top).trans b.ambient)

end QIso.Follow.Tally

