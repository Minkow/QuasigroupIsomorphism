import Quasigroup.EliminationSpace

/-! The direction after a pivot is exactly the intersection with a
kernel. Both inclusions hold even for dependent columns. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

namespace Storage
variable (S : Storage K V C) (r : Equation K V) (D : Flat C) (y : C)

def projection : V →ₗ[K] V :=
  LinearMap.id - ((r.form (S.val y))⁻¹ • r.form).smulRight (S.val y)

theorem projection_value (v : V) :
    S.projection r y v = v + (-(r.form v * (r.form (S.val y))⁻¹)) • S.val y := by
  change v - ((r.form (S.val y))⁻¹ * r.form v) • S.val y = _
  rw [mul_comm,sub_eq_add_neg,neg_smul]

theorem projection_fixes {v : V} (e : r.form v = 0) : S.projection r y v = v := by
  rw [projection_value,e,zero_mul,neg_zero,zero_smul,add_zero]

theorem projects (h : r.form (S.val y) ≠ 0) (v : V) :
    r.form (S.projection r y v) = 0 := by
  rw [projection_value,map_add,map_smul,smul_eq_mul,neg_mul,mul_assoc,inv_mul_cancel₀ h,
    mul_one,add_neg_cancel]

abbrev next := update S.add (S.encode r) D y

theorem forward (A : Submodule K V)
    (e : ∀ v ∈ S.direction D, S.projection r y v ∈ A) : S.direction (S.next r D y) ≤ A := by
  apply S.below
  intro w hw
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hw
  have t := e _ (S.member D m)
  rw [S.law]
  exact (S.projection_value r y (S.val x)) ▸ t

theorem backward :
    S.direction D ≤ (S.direction (S.next r D y)).comap (S.projection r y) := by
  apply S.below
  intro x m
  rw [mem_comap,projection_value,← S.law]
  exact S.member _ (List.mem_map_of_mem m)

theorem intersection (m : y ∈ D.dirs) (h : r.form (S.val y) ≠ 0) :
    S.direction (S.next r D y) = S.direction D ⊓ LinearMap.ker r.form := by
  apply le_antisymm
  · refine S.forward r D y _ (fun v t => ⟨?_,S.projects r y h v⟩)
    rw [projection_value]
    exact (S.direction D).add_mem t ((S.direction D).smul_mem _ (S.member D m))
  intro v t
  have a : S.projection r y v ∈ S.direction (S.next r D y) := S.backward r D y t.1
  rwa [S.projection_fixes r y t.2] at a

end Storage

end QIso.Elimination
