import Quasigroup.SignedPairs

/-! An isotropic vector supported on one pair has a removable residual
coefficient. The extra condition in skew type is its actual quadratic value. -/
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

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

def pivot (d : Side) (i : I) (x : K) := atom d i 1 + atom (opp d) i x

def twist (s : Shape K) : Side → Shape K
  | pos => s
  | neg => reverse s

theorem mate_star (s : Shape K) (d : Side) (x : K) : mate s d x = (twist s d).star x := by
  cases d
  · exact mul_one _
  change -s.σ x * -s.σ s.η = s.σ s.η * s.σ x
  rw [neg_mul_neg,mul_comm]

theorem twist_skew (s : Shape K) (d : Side) (sk : (twist s d).Skew) : s.Skew := by
  cases d
  · exact sk
  have m : s.σ s.η = -1 := sk.eta
  have a := congrArg s.σ m
  rw [s.invol,map_neg,map_one] at a
  intro x
  change x+s.η*s.σ x = 0
  have e : s.σ x = x := sk.identity _
  rw [a,e,neg_one_mul,add_neg_cancel]

theorem pivot_norm (d : Side) (i : I) (x : K) : singular (pivot d i x) = x := by
  rw [pivot,singular_add,singular_atom,opp_opp,row_self,zero_add,mul_one]

theorem half_pair (s : Shape K) (i : I) (x y : K) :
    s.half (Pi.single i x) (Pi.single i y : I → K) = x * s.σ y := by
  rw [half_axis,Pi.single_eq_same]

theorem pivot_star (d : Side) (i : I) (x : K) (m : s.form (pivot d i x) (pivot d i x) = 0) :
    (twist s (opp d)).star x = x := by
  cases d
  · have t : pivot pos i x = (Pi.single i 1, Pi.single i x) :=
      Prod.ext (add_zero _) (zero_add _)
    rw [t,Shape.form] at m
    dsimp only at m
    rw [half_pair,half_pair,map_one,one_mul,mul_one] at m
    change s.σ s.η * s.σ x = x
    rw [sub_eq_zero.mp m,←mul_assoc,mul_comm (s.σ s.η),s.norm,one_mul]
  have t : pivot neg i x = (Pi.single i x, Pi.single i 1) :=
    Prod.ext (zero_add _) (add_zero _)
  rw [t,Shape.form] at m
  dsimp only at m
  rw [half_pair,half_pair,map_one,mul_one,one_mul] at m
  exact (sub_eq_zero.mp m).symm

theorem trace_pivot (d : Side) (i : I) (x : K) (m : s.form (pivot d i x) (pivot d i x) = 0)
    (sq : s.Skew → singular (pivot d i x) = 0) :
    ∃ c, x + (c + mate s (opp d) c) = 0 := by
  have a := pivot_star _ _ _ m
  obtain ⟨c,h⟩ := (twist s (opp d)).traced
    (z := -x) (by rw [map_neg,a]) (by
      intro sk
      have e := sq (twist_skew s _ sk)
      rw [pivot_norm] at e
      rw [e,neg_zero])
  exact ⟨c,by rw [mate_star,h,add_neg_cancel]⟩


end QIso.Signed
