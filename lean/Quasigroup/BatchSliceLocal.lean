import Quasigroup.UnaryKernel

/-! Over a fixed base element, a row only reads the restriction of the kernel tuple to its own coordinates. Missing coordinates can therefore be filled by identities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500

variable (m : Local D B A) (g : H) (j : J)
include m

theorem same (x y : ∀ i, K i) (e : read K (strip j) x = read K (strip j) y)
    (ok : B.ok (g*D.shift x) j) : B.ok (g*D.shift y) j := by
  have one : read K (strip j) (x⁻¹*y) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  have t := (m _ j ok (x⁻¹*y)).mpr (by rw [one]; exact Subgroup.one_mem _)
  rwa [mul_assoc,←map_mul,mul_inv_cancel_left] at t

theorem pad (x : ∀ i, K i) :
    B.ok (g*D.shift (extend (strip j) (read K (strip j) x))) j ↔ B.ok (g*D.shift x) j :=
  ⟨same m g j _ _ (extended _ _),same m g j _ _ (extended _ _).symm⟩

theorem lift :
    (∃ h, π h = π g ∧ B.ok h j) ↔
      ∃ x : Tuple K (strip j), B.ok (g*D.shift (extend (strip j) x)) j := by
  constructor
  · rintro ⟨h,e,u⟩
    obtain ⟨x,rfl⟩ := (D.adjust _ _).mp e.symm
    exact ⟨_,(pad m g j x).mpr u⟩
  rintro ⟨x,u⟩
  exact ⟨_,by rw [map_mul,D.projected,mul_one],u⟩

end QIso.BatchSlice

