import Quasigroup.PointCodeData

/-! Materialize one layer in the source alphabet. The transfer proof handles all ambient permutations in the recorded group even if their extensions off the saved subtable differ. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Outline
variable {β δ W : Type u} [Add W] {P : Table β} {Q : Table α} {B : Profile Q W}
    {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {A : Profile P a.V} (p : Place A H H') (t : Place B K K')
    {v : Sheet H' K'} (y : Hit v)

def material : Layer δ a where
  points := H'.S
  flag x := decide (A.flag x)
  tie x z := decide (A.tie x z)
  row r x := decide (∃ u, p.i u = r ∧ x ∈ A.pos u)

omit [Add W] in
theorem position (x : β) (z : a.V) :
    (material p).row (p.i x) z = true ↔ z ∈ A.pos x := by
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨u,h,k⟩ => p.i.injective h ▸ k,fun k => ⟨x,rfl,k⟩⟩

theorem compatible (h : p.Proved t v) (g : y.group) (m : AddAut a.V) :
    (g,m) ∈ (p.witness t y h).joint ↔ ((material p).query g.val).test m := by
  obtain ⟨s,r⟩ := p.witnesses t y h g
  have known : Actual A A (p.domain y g) s := r
  change Actual A A (p.domain y g) m ↔ _
  rw [Layer.iff]
  constructor
  · intro u
    refine ⟨fun x => Bool.eq_iff_iff.mpr ?_,fun x z => Bool.eq_iff_iff.mpr ?_,?_⟩
    · simp only [material,decide_eq_true_eq]
      exact u.flag x
    · simp only [material,decide_eq_true_eq]
      exact u.tie x z
    intro j hj x
    obtain ⟨b,rfl⟩ := p.lift hj
    apply Bool.eq_iff_iff.mpr
    rw [← p.intern,position,position]
    exact u.pos b x
  rintro ⟨u,v,w⟩
  refine ⟨known.prod,known.base,?_,?_,?_⟩
  · intro x
    simpa only [material,decide_eq_true_eq] using Bool.eq_iff_iff.mp (u x)
  · intro x z
    simpa only [material,decide_eq_true_eq] using Bool.eq_iff_iff.mp (v x z)
  intro b x
  have r := Bool.eq_iff_iff.mp (w _ (p.mem b) x)
  rw [← p.intern,position,position] at r
  exact r

end QIso.PointCode

