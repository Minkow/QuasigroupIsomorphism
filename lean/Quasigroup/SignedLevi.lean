import Quasigroup.SignedBand

/-! Signed transvections. Choosing the lower row first just reverses
the endpoints and twists the coefficient in the upper half. -/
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

def step (s : Shape K) (d : Side) (i j : I) (x : K) : A I K :=
  push s d i (atom (opp d) j (weight s (opp d) x))

theorem weight_sign (s : Shape K) (d : Side) (x : K) :
    weight s (opp d) x * sign s d = -s.σ x := by
  cases d
  · exact mul_one _
  change s.η*s.σ x * -s.σ s.η = _
  rw [mul_neg,mul_right_comm,s.norm,one_mul]

theorem step_apply (s : Shape K) (d : Side) (i j : I) (x : K) (v : V I K) :
    step s d i j x v = v + atom d i (x * row d j v) +
      atom (opp d) j (-s.σ x * row (opp d) i v) := by
  rw [step,push_atom,weight_invol,opp_opp,weight_sign]

theorem step_reverse (s : Shape K) (d : Side) (i j : I) (x : K) :
    step s (opp d) j i (-s.σ x) = step s d i j x := by
  apply AddMonoidHom.ext
  intro v
  rw [step_apply,step_apply,map_neg,s.invol,neg_neg,opp_opp,add_right_comm]

theorem step_pos (s : Shape K) (i j : I) (x : K) :
    step s pos i j x = parallel s i j x := by
  apply AddMonoidHom.ext
  intro v
  rw [step_apply]
  change ((v.1 + Pi.single i (x*v.1 j)) + (0 : I → K),
      (v.2 + (0 : I → K)) + Pi.single j (-s.σ x*v.2 i)) = _
  rw [add_zero,add_zero]
  rfl

theorem step_neg (s : Shape K) (i j : I) (x : K) :
    step s neg i j x = parallel s j i (-s.σ x) := by
  rw [←step_pos,show pos = opp neg from rfl, ←step_reverse s neg i j x]

theorem step_hit (s : Shape K) (d : Side) (i j : I) (x : K) (v : V I K) :
    row d i (step s d i j x v) = row d i v + x * row d j v := by
  rw [step_apply,map_add,map_add,row_self,show row d i (atom (opp d) j
    (-s.σ x * row (opp d) i v)) = 0 by
      simpa only [opp_opp] using row_opp (opp d) i j (-s.σ x * row (opp d) i v),add_zero]

theorem step_miss (s : Shape K) (d : Side) (ne : k ≠ i) (j : I) (x : K) (v : V I K) :
    row d k (step s d i j x v) = row d k v := by
  rw [step_apply,map_add,map_add,row_away _ _ ne,add_zero]
  have z (t : K) : row d k (atom (opp d) j t) = 0 := by
    simpa only [opp_opp] using row_opp (opp d) k j t
  rw [z,add_zero]


end QIso.Signed
