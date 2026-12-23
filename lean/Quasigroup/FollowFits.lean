import Quasigroup.FollowUpdate

/-! Charge the actual list of retained auxiliary spaces against the current visible table, without using any future event. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Carry
variable {l : List Axis.{u}}

structure Fits (s : Stack.Scale) (x : ℝ) (l : List Axis.{u}) : Prop where
  width : volume l ≤ 2*x
  count : l.length*(s.d/(2*s.z)) ≤ x
  field : fields l ≤ l.length*(25*s.z)

namespace Fits
variable {x : ℝ}

theorem empty (s : Stack.Scale) (p : 0 ≤ x) : Fits s x ([] : List Axis.{u}) := by
  constructor <;> simp [volume,fields,p]

theorem step (b : Setup α n z s) (h : C.Proper s) (e : Event n z C D k)
    (u : Fits s C.stage.level l) : Fits s D.stage.level (nextAxes e l) := by
  obtain ⟨t,i,j⟩ := e.account b h
  obtain ⟨w,v,o⟩ := add_cost e l
  constructor
  · linarith [u.width]
  · rw [v,add_mul]
    linarith [u.count]
  rw [o,v,add_mul]
  exact add_le_add j u.field

theorem total (u : Fits s x l) (hx : x ≤ s.d) :
    volume l ≤ 2*s.d ∧ (l.length:ℝ) ≤ 2*s.z ∧ fields l ≤ 50*s.z^2 := by
  have n : (l.length:ℝ) ≤ 2*s.z := by
    have p := u.count.trans hx
    rw [← mul_div_assoc] at p
    apply le_of_mul_le_mul_right _ s.dpos
    linarith [(div_le_iff₀ (show 0 < 2*s.z by linarith [s.zpos])).mp p]
  exact ⟨by linarith [u.width],n,u.field.trans
    ((mul_le_mul_of_nonneg_right n (by linarith [s.zpos])).trans (by ring_nf; exact le_rfl))⟩

end Fits

end QIso.Follow

