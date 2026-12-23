import Quasigroup.FibreResidualSizes
import Quasigroup.FibreWindowWords

/-! Count the actual scalar equations, including their occurrence under distinct roots. There is no assumption that the output of a root comparison has size bounded by the matrix dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Gluing Glue Glue.Active RowCost FibreWindow Finset Module
universe u
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P}
    {E : V.Names → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]
    {p : ℕ} [Fact p.Prime] [∀ i, Module (ZMod p) (E i)] (L : V.Equations 3 (ZMod p) E)
    {n k z : ℕ} (base : Fintype.card α ≤ n) (big : 2 ≤ n) (hz : 1 ≤ z)
    (small : k ≤ z^6) (cap : ∀ i, Nat.card (E i) ≤ n^k)
set_option maxHeartbeats 810000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 340000
include base big hz

omit [Fact p.Prime] in
theorem roots (V : Family P) :
    Nat.card (Index V.Names (limit z)) ≤ n^(80*z^2) := by
  change Nat.card ↥{S : Finset V.Names | S.card ≤ 8*limit z} ≤ _
  rw [Nat.card_coe_set_eq]
  exact RowCost.roots V base big hz

include small cap

theorem equations : (system L (limit z)).length ≤ n^(560*z^8) := by
  have h := count_system L (limit z)
    (fun j => L.quotient_size j j.property.2 (by omega : 0 < n) cap)
  refine h.trans ((Nat.mul_le_mul (roots base big hz V)
    (FibreTrail.count base big hz small V)).trans ?_)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by
    have := Nat.pow_le_pow_right hz (by decide : 2 ≤ 8)
    omega)

end QIso.FibreResidual

