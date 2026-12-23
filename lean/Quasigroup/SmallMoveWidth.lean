import Quasigroup.SmallMoveCopies
import Quasigroup.SmallMoveRecover

/-! Use half the logarithmic cutoff to recognize the normal component before testing the actual central quotient. This avoids any promise that the group order alone decides whether the component survives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
  {m l c d : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

def width (a l : ℕ) := 4*a^2/l^2

theorem width_le {n t f a : ℕ} (large : l^2/2 < a*t) (pos : 0 < l)
    (count : a = f*t*n) : 2*f*n ≤ width a l := by
  have low : l^2 ≤ 2*(a*t) := by omega
  rw [width,Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ ≤ 2*f*n * (2*(a*t)) := Nat.mul_le_mul_left _ low
    _ = 4*a*(f*t*n) := by ring
    _ = _ := by rw [←count]; ring

theorem detected (law : PrimitiveLaw.{u,v,w} p c) (pos : 0 < Q.a)
    (i : Q.Irreducible) (a : Primitive Q)
    (cost : needed c Q.a ≤ l^2/2) (floor : 8*Q.a ≤ l^2/2)
    (many : p^(l^2) < Nat.card Q.Marginal) :
    Live Q (p^(l^2/2)) := by
  have r : max 5 c * Q.a ≤ needed c Q.a := Nat.mul_le_mul_right _ (le_max_right ..)
  apply (filtered law pos i a (Nat.pow_le_pow_right
    (Fact.out : p.Prime).pos (r.trans cost))).resolve_left
  intro small
  rw [←pow_add] at small
  exact many.not_ge (small.2.trans (Nat.pow_le_pow_right
    (Fact.out : p.Prime).pos (by omega)))

variable (i : Q.Irreducible) (a : Primitive Q) (pos : 0 < Q.a)
    (cost : needed c Q.a ≤ l^2/2) (floor : 8*Q.a ≤ l^2/2)
    (h : Live Q (p^(l^2/2)))
include i a pos cost floor h

theorem found :
    ∃ g : retained Q (p^(l^2/2)), g ∉ center (retained Q (p^(l^2/2))) ∧
      Nat.card (moved (Q.Marginal.subtype g.val)) ≤ p^width Q.a l := by
  obtain ⟨T⟩ := h.realize pos le_rfl
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos cost) i a
  have large : l^2/2 < Q.a*T.rank :=
    (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp (h.order.trans_le T.price)
  have big : 9 ≤ T.rank := by nlinarith
  haveI : (retained Q (p^(l^2/2))).Normal :=
    ⟨fun y hy x => Cut.normal _ _ x (mem_top _) y hy⟩
  obtain ⟨g,nc,t⟩ := thin_root T i a big
  obtain ⟨n,b,e⟩ := T.copies i a big
  have lpos : 0 < l := by by_contra! z; rw [Nat.eq_zero_of_le_zero z] at floor; omega
  exact ⟨g,nc,(moved_copies T b e t).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (width_le large lpos (copy_dimension T b)))⟩

end QIso.SmallMove

