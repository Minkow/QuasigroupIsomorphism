import Quasigroup.PrimeSchedule
import Quasigroup.FlagShearRoute

/-! Keep the eighth-power position bound at every intermediate board in the actual prime pass. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts Short Schreier FlagShear Board Adic
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d a M c : ℕ}
set_option maxHeartbeats 1100000

variable {H N : Subgroup G} {b : Board G}

theorem next_room (p : Pass b H n) (limit : extent n b ^ (8^(t+1)) ≤ M) :
    extent n p.next ^ (8^t) ≤ M :=
  (Nat.pow_le_pow_left (step_extent p) _).trans (by
    rw [← pow_mul,← pow_succ' 8 t]
    exact limit)

theorem room (limit : extent n b ^ (8^t) ≤ M) : b.degree + 1 ≤ M :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
    ((Nat.le_self_pow (pow_ne_zero t (by decide : 8 ≠ (0 : ℕ))) (extent n b)).trans limit)

variable [Finite G] {test : G → List G → Bool}
    (pol : Policy G a d M) (ok : ∀ g S, test g S = true ↔ g ∈ groupOf S)
    (small : Nat.card G ≤ 2^a)

def supply {H N : Subgroup G} {t : ℕ} :
    (s : Series n H N t) → Series.Schedule d c s → (b : Board G) → (fix : b.Fixed H) →
    extent n b ^ (8^t) ≤ M → (s.route test ok b fix).need
  | .stop, _, _, _, _ => PUnit.unit
  | .step x s, r, b, fix, limit =>
    let p := x.eliminate test ok b fix
    (x.supply pol ok r.1.val small b fix ((Nat.le_succ _).trans (room limit)),
      supply s r.2 p.next p.fixed (next_room p limit))

end QIso.ShearPlan

