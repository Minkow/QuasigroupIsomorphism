import Quasigroup.SignedBrackets
import Quasigroup.SignedMark

/-! The full group commutator has no higher-order corrections. All
remaining off-diagonal root moves therefore lie in the two-subgroup join. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

theorem expand {E : Type*} [Ring E] {u v w : E} (br : u*v-v*u = w)
    (a : w*u = 0) (b : w*v = 0) : (1+u)*(1+v) = (1+w)*(1+v)*(1+u) := by
  have t : w*(v*u) = 0 := by rw [←mul_assoc,b,zero_mul]
  rw [mul_assoc (1+w)]
  simp only [add_mul,mul_add,one_mul,mul_one,t,a,b]
  rw [←br]
  abel

theorem as_diff (s : Shape K) (d e : Side) (i j : I) (x : K) :
    push s d i (atom e j x) = 1 + diff s d i e j x := (add_sub_cancel _ _).symm

theorem exchange (s : Shape K) (d e f : Side) (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j)
    (x : K) :
    push s d i (atom e k x) * push s (opp d) i (atom f j 1) =
      push s e k (atom f j (s.σ (x * sign s d))) *
        push s (opp d) i (atom f j 1) * push s d i (atom e k x) := by
  simp only [as_diff]
  exact expand (bracket s d e f ik il kl x) (kills_left s d e f ik il kl _ _)
    (kills_right s (opp d) e f ik il kl _ _)

namespace Component
variable (F : Component s I G)

theorem commutator {u v w : G} (a : u ∈ F.D) (b : v ∈ F.D) (c : w ∈ F.D)
    (ha : acts (V I K) u = push s d i (atom e k x))
    (hb : acts (V I K) v = push s (opp d) i (atom f j 1))
    (hc : acts (V I K) w = push s e k (atom f j (s.σ (x * sign s d))))
    (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j) :
    u*v = w*v*u := by
  apply F.same (F.D.mul_mem a b) (F.D.mul_mem (F.D.mul_mem c b) a)
  rw [map_mul,map_mul,map_mul,ha,hb,hc]
  exact exchange _ _ _ _ ik il kl _

end Component

end QIso.Signed
