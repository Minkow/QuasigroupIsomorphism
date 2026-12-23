import Quasigroup.CliffordRankOne
import Quasigroup.SignedCommutator
import Quasigroup.SignedMoveAut
import Quasigroup.SignedQuadratic
import Quasigroup.WittRecover

/-! A third hyperbolic pair puts every necessary elementary move into the derived group of the full isometry group. Only the two elementary preservation identities are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

open Parabolic Parabolic.Side Signed
variable {E} {O : Polar.Model K E.U} {n : ℕ}
  (C : Polar.Chart O n) [DecidableEq C.I] {i j k : C.I}

def root (d e : Side) (m : i ≠ j) (x : K) : E.U ≃ₗ[K] E.U :=
  (C.b.trans ((moveAut O.s d e m x).prodCongr (LinearEquiv.refl K C.W))).trans C.b.symm

theorem coords (d e : Side) (m : i ≠ j) (x : K) (z : E.U) :
    C.b (root C d e m x z) =
      (push O.s d i (atom e j x) (C.b z).1,(C.b z).2) :=
  C.b.apply_symm_apply _

set_option maxHeartbeats 580000

theorem preserves (d e : Side) (m : i ≠ j) (x : K) :
    root C d e m x ∈ isometries O := by
  constructor
  · intro y z
    rw [C.value,C.value,coords,coords,form_move _ _ _ m]
  intro z
  cases a : O.marked with
  | false => rw [(O.plain a).1]; rfl
  | true => rw [C.mark a,C.mark a,coords,singular_move (O.extra a).1 _ _ m]

theorem bracket (d e : Side) (m : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (x : K) :
    ⁅root C pos d ki (O.s.σ.symm x),root C neg e kj 1⁆ = root C d e m x := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.ext
  intro z
  apply C.b.injective
  simp only [LinearEquiv.mul_apply,coords]
  have h := Signed.exchange O.s pos d e ki kj m (O.s.σ.symm x)
  rw [sign,mul_one,RingEquiv.apply_symm_apply] at h
  exact Prod.ext (DFunLike.congr_fun h (C.b z).1) rfl

theorem in_derived (d e : Side) (m : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (x : K) :
    root C d e m x ∈ ⁅isometries O,isometries O⁆ := by
  rw [←bracket C d e m ki kj]
  exact Subgroup.commutator_mem_commutator (preserves C _ _ _ _) (preserves C _ _ _ _)

end Embedded

end QIso.Clifford

