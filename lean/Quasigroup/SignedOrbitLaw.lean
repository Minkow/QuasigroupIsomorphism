import Quasigroup.SignedOrbitIdentity

/-! The operator computation proves a relation of group elements inside
the faithful component. The whole ambient group need not act faithfully. -/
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

theorem push_diff (s : Shape K) (d : Side) (i : I) (e : Side) (k : I) (x : K)
    (z : V I K) : push s d i (atom e k x) z = z + diff s d i e k x z := by
  change _ = z + (push s d i (atom e k x) z - z)
  exact (add_sub_cancel _ _).symm

theorem own_law (s : Shape K) (d e : Side) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (x : K) :
    let r := turn s d i j
    let u := push s d i (atom e k x)
    u*(r*r)*u = r*u*r := by
  apply AddMonoidHom.ext
  intro z
  change push s d i (atom e k x)
    (turn s d i j (turn s d i j (push s d i (atom e k x) z))) =
    turn s d i j (push s d i (atom e k x) (turn s d i j z))
  simp only [push_diff,map_add,no_second s d e ij ik jk]
  have m := first_order s d e ij ik jk x z
  conv_rhs => rw [←m]
  abel

namespace Component
variable (F : Component s I G)
include F

omit [DecidableEq I] in
theorem same (m : g ∈ F.D) (n : r ∈ F.D) (e : acts (V I K) g = acts (V I K) r) :
    g = r := by
  apply inv_mul_eq_one.mp
  apply F.inj _ (F.D.mul_mem (F.D.inv_mem m) n)
  intro x
  rw [mul_smul,inv_smul_eq_iff]
  exact DFunLike.congr_fun e.symm x

theorem root_law (m : g ∈ F.D) (n : r ∈ F.D)
    (u : acts (V I K) g = push s d i (atom e k x)) (v : acts (V I K) r = turn s d i j)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : OrbitLaw r g := by
  apply F.same (F.D.mul_mem (F.D.mul_mem m (F.D.mul_mem n n)) m)
    (F.D.mul_mem (F.D.mul_mem n m) n)
  simp only [map_mul,u,v]
  exact own_law _ _ _ ij ik jk _

end Component

end QIso.Signed
