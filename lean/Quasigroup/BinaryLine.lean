import Quasigroup.EqualNorm

/-! In characteristic two, match the alternating status of the
orthogonal complements. If both complements are alternating the
two vectors already coincide. Otherwise use one intermediate vector. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

namespace Form
variable (B : Form K V)

namespace Binary
variable {B} (h : B.Binary) {x y : V}
include h

theorem locked (nx : B x x ≠ 0) (only : ¬ B.outside x) (z : V) :
    B z z + (B x z / B x x)^2 * B x x = 0 := by
  rw [← h.times,← h.sum]
  by_contra ne
  exact only ⟨_,by rw [B.add,B.scale,div_mul_cancel₀ _ nx,h.twice_zero],ne⟩

theorem unique (nx : B x x ≠ 0) (eq : B x x = B y y)
    (ox : ¬B.outside x) (oy : ¬B.outside y) : x = y := by
  have ny : B y y ≠ 0 := eq ▸ nx
  apply sub_eq_zero.mp
  apply B.reg
  intro z
  have e := (h.locked nx ox z).trans (h.locked ny oy z).symm
  rw [← eq] at e
  rw [B.sub_left,sub_eq_zero]
  exact (div_left_inj' nx).mp (h.square (mul_right_cancel₀ nx (add_left_cancel e)))

theorem pair [Finite K] (ox : B.outside x) (a : K) : ∃ s, B x s = 0 ∧ B s s = a := by
  obtain ⟨u,hu,nu⟩ := ox
  obtain ⟨c,hc⟩ := h.normalize nu a
  exact ⟨_,by rw [B.scale,hu,mul_zero],hc⟩

theorem intermediate [Finite K] (nx : B x x ≠ 0) (yx : B y x = B x x)
    (ox : B.outside x) (oy : B.outside y) :
    ∃ z, B z z = B x x ∧ B x z = 0 ∧ B y z ≠ B x x := by
  obtain ⟨s,xs,ss⟩ := h.pair ox (B x x)
  by_cases ys : B y s = B x x
  · obtain ⟨t,yt,tt⟩ := h.pair oy (B x x)
    let b := B x t / B x x
    have bx : b * B x x = B x t := div_mul_cancel₀ _ nx
    refine ⟨t + (b • x + b • s),?_,?_,?_⟩
    · rw [h.sum,h.sum,h.times,h.times,ss,tt,h.twice_zero,add_zero]
    · rw [B.add,B.add,B.scale,B.scale,xs,mul_zero,add_zero,bx,h.twice_zero]
    rw [B.add,B.add,B.scale,B.scale,yt,yx,ys,h.twice_zero,add_zero]
    exact Ne.symm nx
  exact ⟨s,ss,xs,ys⟩

end Binary

theorem line [Finite V] [Finite K] {x y : V} (nx : B x x ≠ 0)
    (eq : B x x = B y y) (tag : B.outside x ↔ B.outside y) :
    B.carries 0 x y := by
  by_cases phase : B.Phase
  · exact B.with_phase nx eq phase
  obtain ⟨two,id,eps⟩ := B.no_phase nx phase
  have h : B.Binary := ⟨two,id,eps⟩
  by_cases ox : B.outside x
  · by_cases yx : B y x = B x x
    · obtain ⟨z,zz,xz,yz⟩ := h.intermediate nx yx ox (tag.mp ox)
      exact B.join (B.align zz.symm (by rw [B.flip_zero xz]; exact Ne.symm nx))
        (B.align (zz.trans eq) (by rw [zz]; exact yz))
    exact B.align eq yx
  rw [h.unique nx eq ox (mt tag.mpr ox)]
  exact B.refl _ _

end Form
end QIso.Sesqui
