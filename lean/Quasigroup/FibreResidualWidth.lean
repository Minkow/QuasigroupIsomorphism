import Quasigroup.FibreResidualCount

/-! The extra columns are charged by dimension. A product of correction spaces contributes the sum of their dimensions. -/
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
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 340000
include base big hz

include small cap in
theorem width : (directions L (limit z)).length ≤ n^(560*z^8) := by
  have a := size L (limit z) (by omega : 0 < n) cap (fun j => j.property.2)
  have h := V.index_count.trans base
  have col := Nat.mul_le_mul (roots base big hz V) (Nat.mul_le_mul_right (n^k) h)
  have row := Nat.mul_le_mul_right (n^(k*3)) (FibreTrail.triples base big V)
  have f := small.trans (Nat.pow_le_pow_right hz (by decide : 6 ≤ 8))
  have g := Nat.pow_le_pow_right hz (by decide : 2 ≤ 8)
  have w := Nat.one_le_pow 8 z hz
  have pos : 0 < n := by omega
  have u : n^6*n^(k*3) ≤ n^(82*z^8) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  have v : n^(80*z^2)*(n*n^k) ≤ n^(82*z^8) := by
    rw [←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  refine a.trans ((Nat.add_le_add (row.trans u) (col.trans v)).trans ?_)
  rw [←two_mul]
  refine (Nat.mul_le_mul_right _ big).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right pos (by omega)

end QIso.FibreResidual

