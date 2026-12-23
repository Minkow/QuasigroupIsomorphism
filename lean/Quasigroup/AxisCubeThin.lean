import Quasigroup.AxisCubeBound

/-! The size of the coefficient group enters logarithmically. Five supported coordinates and six times the requested number of copies suffice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisCube
open Planes Planes.PlanarSL Cross
universe u v w t
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N]
    {M : Type u} [AddCommGroup M] {G : Type t} [Group G]
    {p d : ℕ} [Fact p.Prime] [CharP K p] {m q r : ℕ}
local notation "End" => AddMonoid.End
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 13700

open AxisFrame AxisRank
variable (ρ : Rep (Matrix.SpecialLinearGroup N K) M) [Finite M]
    (order : Nat.card M = p^d) (small : 2*d < m^3) (wide : 3 ≤ m)
    (inside : Fintype.card I ≤ 2*m) (room : 6*m ≤ Fintype.card N)
    (x : Matrix.SpecialLinearGroup I K)

omit [Fact p.Prime] in
theorem exponent {a : ℕ} {A : Type u} (low : 2 ≤ p)
    (order : Nat.card A = p^d) (cap : Nat.card A ≤ 2^a) : d ≤ a :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left low _).trans (order.symm.trans_le cap))

include order
theorem thin (f : Split K I N) (per : x^q = 1) (cop : q.Coprime p)
    {a : ℕ} (cap : Nat.card M ≤ 2^a) (few : Fintype.card I ≤ 5)
    (w : 3 ≤ r) (limit : 2*a < r^3) (size : 6*r ≤ Fintype.card N) :
    moved (act ρ (f.push x))^r ≤ Nat.card M^2 := by
  have n := exponent (Fact.out : p.Prime).two_le order cap
  have m := Nat.mul_le_mul_left r few
  exact bound ρ order ((Nat.mul_le_mul_left 2 n).trans_lt limit) w
    (by omega) size x f per cop (by omega)

end QIso.AxisCube

