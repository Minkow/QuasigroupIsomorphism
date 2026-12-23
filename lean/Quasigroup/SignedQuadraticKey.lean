import Quasigroup.SignedExpansion
import Quasigroup.ParityHyperbolic

/-! Quadratic values on the signed unit vectors determine a quadratic
refinement with given polarization, including in characteristic two. -/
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

open Matrix

def quadraticKey (K : Type u) [Field K] (I : Type v) [Fintype I] [DecidableEq I]
    [DistribMulAction G (V I K)] (g : G) : V I K :=
  (fun i => singular (col K g pos i),fun i => singular (col K g neg i))

omit [DecidableEq I] in
theorem square_scale (z : V I K) (x : K) : singular (x • z) = x * (x * singular z) := by
  rw [singular,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,dotProduct_smul]
  rfl

theorem Isometry.at_entry (h : Isometry s I g) (d : Side) (i : I) (x : K) :
    singular (g • atom d i x) = x * (x * row d i (quadraticKey K I g)) := by
  have t : atom d i x = x • atom d i (1:K) := by rw [atom_smul,mul_one]
  rw [t,h.linear,square_scale]
  cases d <;> rfl

theorem Isometry.refinement (a : Isometry s I g) (b : Isometry s I r)
    (sk : s.Skew) (e : quadraticKey K I g = quadraticKey K I r) (z : V I K) :
    singular (g • z) = singular (r • z) := by
  refine by_atoms (fun v => singular (g • v) = singular (r • v)) ?_ ?_ ?_ z
  · simp only [smul_zero]
  · intro x y u v
    have pol (x y : V I K) :
        singular (x+y) = singular x + singular y + s.form y x :=
      (Frame.hyperbolic sk).pol x y
    rw [smul_add,smul_add,pol,pol,a,b,u,v]
  intro d i x
  rw [a.at_entry,b.at_entry,e]

end QIso.Signed
