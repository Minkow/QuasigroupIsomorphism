import Quasigroup.MatrixMeetTensor

/-! The tensor coefficients are the whole tensor, with no unspecified subquotient. The target and the displacement use the same origin. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
variable (B : Axis.{u})
variable (H : Subgroup (Pair B))
attribute [local instance] targetAction sourceDual diagonal

def displacement : Patch H (Form B) :=
  Patch.fromFunction (fun g => g • encode B 1 - encode B 1) (by
    intro x y
    dsimp only
    rw [mul_smul,smul_sub]
    abel)

def problem : Tensor.Problem.{u,u,u} B.p := by
  letI : Finite (Covector B.p B.V) := finite_homs _ _
  letI : Module.Finite (ZMod B.p) (Covector B.p B.V) := Module.Finite.of_finite
  exact {
    G := H, X := Covector B.p B.V, Y := B.V, M := Form B
    R := Section.graphOf (AddMonoidHom.id _) Function.surjective_id (fun _ _ => rfl)
    P := displacement B H }

theorem dimensions :
    (problem B H).a = B.dim ∧ (problem B H).b = B.dim :=
  ⟨(linearize B.p B.V (ZMod B.p)).finrank_eq.trans Subspace.dual_finrank_eq,rfl⟩

theorem fits : (problem B H).Fits B.dim :=
  ⟨(dimensions B H).1.le,(dimensions B H).2.le⟩

def goal (w : AddAut B.V) := encode B w - encode B 1

theorem equation (g : H) (w : AddAut B.V) :
    (problem B H).P.error g = goal B w ↔ g.val.1 * g.val.2⁻¹ = w := by
  change (displacement B H).error g = _ ↔ _
  rw [displacement,Patch.fromFunction_value,goal,sub_left_inj,moves]

theorem run (R : (problem B H).Run) (w : AddAut B.V) :
    (R (goal B w)).calls ≤ (Nat.card B.V)^52 ∧
    ∀ g : H, g.val.1 * g.val.2⁻¹ = w ↔ (R (goal B w)).reply.val.denotes g := by
  have e := (problem B H).direct _ (fits B H).1 (fits B H).2 R (goal B w)
  rw [B.size,← pow_mul,Nat.mul_comm B.dim]
  exact ⟨e.1,fun g => (equation B H g w).symm.trans (e.2 g)⟩

end QIso.MatrixMeet

