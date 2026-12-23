import Quasigroup.TargetTests

/-! Individual source lifts follow by taking ratios in a single
comparison fiber at a time. No simultaneous section is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace Model
variable (m : Model D B A)
include m

theorem pick (g : H) (j : J) : ∃ h, π h = π g ∧ B.target h j := by
  obtain ⟨x,h⟩ := m.perRow g (B.back g j)
  have e : π (g*D.shift x) = π g := by rw [map_mul,D.projected,mul_one]
  exact ⟨_,e,by rwa [Extension.Tests.target,B.back_equal e]⟩

theorem source_lift (g : H) (j : J) : ∃ h, π h = π g ∧ B.pass h j := by
  obtain ⟨a,ha,ta⟩ := m.pick 1 j
  obtain ⟨b,hb,tb⟩ := m.pick g j
  have e := B.diff a b j ta tb
  rw [B.back_equal ha,B.back_one,id_eq] at e
  exact ⟨a⁻¹*b,by rw [map_mul,map_inv,ha,hb,map_one,inv_one,one_mul],e⟩

theorem left_lift (g : H) (j : J) : ∃ x, B.pass (D.shift x*g) j := by
  obtain ⟨a,e,h⟩ := m.source_lift g j
  obtain ⟨x,hx⟩ := (D.fiber (a*g⁻¹)).mp (by rw [map_mul,map_inv,e,mul_inv_cancel])
  exact ⟨x,by rwa [hx,inv_mul_cancel_right]⟩

theorem pure_lift (j : J) : ∃ x, B.target (D.shift x) j := by
  obtain ⟨a,e,h⟩ := m.pick 1 j
  obtain ⟨x,rfl⟩ := (D.fiber a).mp (e.trans (map_one _))
  exact ⟨x,h⟩

end Model
end QIso.Glue.Active
