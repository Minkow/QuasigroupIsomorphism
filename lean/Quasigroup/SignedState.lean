import Quasigroup.SignedRegular

/-! Keep the current isometry throughout the reduction. Its action on
an unprocessed basis vector has no entries in the protected complement. -/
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

structure State (s : Shape K) (form : Bool) (J : Set I) [DistribMulAction G (V I K)] (g : G) :
    Prop where
  regular : Regular s form I g
  out : OutsideFixed K J g

def col (K : Type u) [Field K] [DistribMulAction G (V I K)] (g : G) (d : Side) (i : I) :=
  g • atom d i (1:K)

omit [Fintype I] in
theorem col_mul (K : Type u) [Field K] [DistribMulAction G (V I K)]
    (r g : G) (d : Side) (i : I) :
    col K (r*g) d i = r • col K g d i := mul_smul ..

namespace State
variable (h : State s form J g)
include h

theorem change (u : r ∈ F.region form J) : State s form J (r*g) :=
  ⟨(F.regular u).mul h.regular,(F.outside u).mul h.out⟩

theorem remote_row (F : Component s I G) (m : i ∈ J) (a : k ∉ J) (d e : Side) :
    row e k (col K g d i) = 0 :=
  ((F.iso g).reads (h.out _ _ a _) _).trans (row_away e d (by rintro rfl; contradiction) _)

theorem linear_row (m : form = false) (i k : I) (d : Side) :
    row (opp d) k (col K g d i) = 0 := by
  have z : keep (opp d) (col K g d i) = 0 := by
    rw [col,h.regular.half m (opp d),show keep (opp d) (atom d i (1:K)) = 0 from
      deletes _ _,smul_zero]
  have a (e : Side) (x : V I K) : row e k (keep e x) = row e k x := by cases e <;> rfl
  rw [←a,z,map_zero]

theorem quadratic (sk : s.Skew) (d : Side) (i : I) : singular (col K g d i) = 0 := by
  rw [col,h.regular.quad sk,singular_atom]

end State

end QIso.Signed
