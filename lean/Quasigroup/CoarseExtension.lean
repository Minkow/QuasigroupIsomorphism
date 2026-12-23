import Quasigroup.RestrictedMotion
import Quasigroup.LayerQuotient

/-! Exact sequence of the coarse child. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {Q : Type w} [Group Q] {q : H →* Q}

namespace LayerQuotient
variable {D} (L : D.LayerQuotient q)

def base : Q →* G := factor q π L.onto (L.kernel.le.trans D.inside)

theorem base_eq (h : H) : L.base (q h) = π h := factored _ _ _ _ _

include L in
theorem kill_le :
    (product (Active.π T)).ker ≤ (q.comp D.shift).ker := by
  intro x hx
  exact (L.kills x).mpr hx

def coarseShift : (∀ i, upper T i) →* Q :=
  factor (product (Active.π T)) (q.comp D.shift) representation L.kill_le

theorem coarse_eq (x : ∀ i, T i) :
    L.coarseShift (product (Active.π T) x) = q (D.shift x) :=
  factored (product (Active.π T)) (q.comp D.shift) representation L.kill_le x

def coarse : Extension (upper T) L.base where
  shift := L.coarseShift
  inj := by
    intro x y
    obtain ⟨z,rfl⟩ := representation x
    obtain ⟨w,rfl⟩ := representation y
    rw [L.coarse_eq,L.coarse_eq]
    have rev : (q.comp D.shift).ker ≤ (product (Active.π T)).ker :=
      fun x h => (L.kills x).mp h
    exact forced_value rev
  fiber a := by
    obtain ⟨g,rfl⟩ := L.onto a
    rw [L.base_eq,D.fiber]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,L.coarse_eq x⟩
    rintro ⟨y,e⟩
    obtain ⟨x,rfl⟩ := representation y
    rw [L.coarse_eq] at e
    apply (D.fiber _).mp
    rw [← L.base_eq,← e,L.base_eq,D.projected]

theorem intertwine (g : H) (x : ∀ i, T i) :
    product (Active.π T) (D.byLift g x) = L.coarse.byLift (q g) (product (Active.π T) x) :=
  Extension.intertwine (D := L.coarse) (E := D) q (Active.π T)
    (fun y => (L.coarse_eq y).symm) g x

theorem motion (m : D.Respects) : L.coarse.Respects := by
  intro a i
  obtain ⟨g,rfl⟩ := L.onto a
  obtain ⟨k,hk⟩ := m.layer g i
  refine ⟨k,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := representation z
  rw [← L.intertwine,lower_point,lower_point,hk]

end LayerQuotient
end QIso.Glue.Active.Extension
