import Quasigroup.SignedIndexKey

/-! After elimination, the last hyperbolic pair is a complete key for
a left coset of the elementary group when applied to the inverse input. -/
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

theorem HasRoots.residual [Finite K] (h : HasRoots F form J) (jJ : j ∈ J)
    (sub : H ≤ F.D) (all : ∀ g ∈ H, State s form J g) :
    (F.region form J).relIndex H ≤ Nat.card (V I K)^2 := by
  choose u mem fixed using fun g : H => h.trim (all _ g.property) jJ
  let code := fun g : H => values K I (u g * g.val) j
  suffices t : (F.region form J).relIndex H ≤ Nat.card (V I K × V I K) by
    simpa only [Nat.card_prod,pow_two] using t
  refine right_index _ _ code ?_
  intro a b e
  have holds (g : H) : u g * g.val ∈ F.D :=
    F.D.mul_mem (F.sub _ _ (mem g)) (sub g.property)
  have eq := F.by_last (holds a) (holds b) (fixed a).out (fixed b).out e
  have w : a.val*b.val⁻¹ = (u a)⁻¹ * u b := by
    rw [eq_inv_mul_iff_mul_eq,←mul_assoc,eq,mul_inv_cancel_right]
  rw [w]
  exact (F.region _ _).mul_mem ((F.region _ _).inv_mem (mem a)) (mem b)

def walls (G : Type w) [Group G] (K : Type u) [Field K] [DistribMulAction G (V I K)]
    (J : Set I) : Subgroup G where
  carrier := {g | OutsideFixed K J g}
  one_mem' := fun _ _ _ _ => one_smul _ _
  mul_mem' := OutsideFixed.mul
  inv_mem' {g} h := by
    intro d i m x
    exact inv_smul_eq_iff.mpr (h d i m x).symm

theorem Component.fixed_outside (F : Component s I G) :
    F.region form J ≤ walls G K J := fun _ m => F.outside m


end QIso.Signed
