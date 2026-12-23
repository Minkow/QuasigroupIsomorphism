import Quasigroup.JointBaseTrack

/-! Sift any requested function against a given list. If a listed-group element realizes the requested images, the procedure returns that element. An unrealizable request is checked separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p m : ℕ}

namespace Track
variable {C : Type w} [Group C] {G : Type u} [Group G] (B : Track.{w,t} p m C)

variable (U : Track.{u,t} p m G) (S : List G)

def siftTable := Sims.table U.U (p^m) S

def request (q : U.Ω → U.Ω) : G := Sims.align U.U (U.siftTable S) q

theorem table_size (short : U.U.length ≤ m) : (U.siftTable S).length ≤ m*p^m :=
  (Sims.length U.U _ _).trans (Nat.mul_le_mul_right _ short)

theorem table_capacity : (U.siftTable S).length ≤ p^m*p^m :=
  (Sims.length U.U _ _).trans (Nat.mul_le_mul_right _ U.length)

theorem realizes {g : G} (e : g ∈ groupOf S) (q : U.Ω → U.Ω)
    (h : ∀ x, g • x = q x) : U.request S q = g := by
  have full : Sims.Base (⊤ : Subgroup G) (U.U ++ []) := by rw [List.append_nil]; exact U.ok
  have a := (Sims.alignment U.points full S q e (fun x _ => h x)).2
  rw [List.append_nil] at a
  apply inv_mul_eq_one.mp
  apply U.ok _ (Subgroup.mem_top _)
  intro x m
  rw [mul_smul,h,←a _ m]
  exact inv_smul_smul _ _

end Track

end QIso.Tensor.Problem
