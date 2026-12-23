import Quasigroup.QuotientTests

/-! The row group of the quotient tests is exactly the image
of the original row group, before any repeated restrictions. -/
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

variable {J : Type r} {strip : J → Finset I} {A : System T strip}
    (B : Tests π J)

theorem pure (m : Local D B A) {g : H} {j : J} (ok : B.ok g j) (x : ∀ i, T i) :
    (L.tests B).ok (q g * L.coarse.shift (product (Active.π T) x)) j ↔
      read (upper T) (strip j) (product (Active.π T) x) ∈ (A.coarse (Active.π T)).rows j := by
  rw [A.row_image]
  change (∃ h, q h = q g * L.coarseShift (product (Active.π T) x) ∧ B.ok h j) ↔ _
  rw [L.coarse_eq]
  constructor
  · rintro ⟨h,e,hh⟩
    have eg : π g = π h := by
      rw [← L.base_eq g,← L.base_eq h,e,map_mul,L.base_eq,L.base_eq,D.projected,mul_one]
    obtain ⟨y,rfl⟩ := (D.adjust g h).mp eg
    rw [map_mul] at e
    refine ⟨y,(m g j ok y).mp hh,L.coarse.inj ?_⟩
    change L.coarseShift _ = L.coarseShift _
    rw [L.coarse_eq,L.coarse_eq]
    exact mul_left_cancel e
  rintro ⟨y,hy,e⟩
  refine ⟨g*D.shift y,?_,(m g j ok y).mpr hy⟩
  rw [map_mul,← L.coarse_eq,e,L.coarse_eq]

theorem local_rows (m : Local D B A) :
    Local L.coarse (L.tests B) (A.coarse (Active.π T)) := by
  rintro a j ⟨g,rfl,ok⟩ z
  obtain ⟨x,rfl⟩ := representation z
  exact L.pure B m ok x

theorem model (m : Model D B A) : Model L.coarse (L.tests B) (A.coarse (Active.π T)) :=
  (L.local_rows B m.local_rows).model (L.valid B m)

end LayerQuotient
end QIso.Glue.Active.Extension
