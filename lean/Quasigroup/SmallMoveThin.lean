import Quasigroup.CliffordCommutant

/-! A root element moves a nonzero vector and its differences factor through two field entries. It cannot be central on a homogeneous simple constituent of dimension greater than two. -/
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
variable {E : Embedded N} {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

def Thin (E : Embedded N) (K : Type v) (g : N) : Prop :=
  (∃ x, E.act g x - x ≠ 0) ∧
  ∃ (u : E.U → K × K) (v : K × K → E.U), ∀ x, E.act g x - x = v (u x)

omit [Module K E.U] [Field K] in
theorem central_endo {g : N} (z : g ∈ center N) :
    E.endo (E.act g).toAddMonoidHom := by
  intro h x
  have e := congrArg E.act (mem_center_iff.mp z h)
  rw [map_mul,map_mul] at e
  exact DFunLike.congr_fun e.symm x

theorem noncentral [N.Normal] (i : Q.Irreducible) (a : Primitive Q) (w : E.RankOne K)
    (bound : Nat.card (K × K) < Nat.card E.U) {g : N} (t : Thin E K g) :
    g ∉ center N := by
  intro z
  obtain ⟨⟨x,nz⟩,u,v,h⟩ := t
  haveI := E.finite_field K
  have miss : ¬ Function.Injective u := fun e =>
    bound.not_ge (Nat.card_le_card_of_injective _ e)
  rw [Function.Injective] at miss
  push_neg at miss
  obtain ⟨y,b,e,ne⟩ := miss
  have eq : E.act g (y-b) = y-b := by
    rw [map_sub]
    have l := (h y).trans ((congrArg v e).trans (h b).symm)
    rw [←sub_add_cancel (E.act g y) y,l]
    abel
  have one : E.endo (AddMonoidHom.id E.U) := fun _ _ => rfl
  have same := Embedded.unique i a (central_endo (E := E) z) one w (sub_ne_zero.mpr ne) eq
  exact nz (sub_eq_zero.mpr (DFunLike.congr_fun same x))

end QIso.SmallMove

