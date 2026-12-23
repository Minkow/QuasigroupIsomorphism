import Quasigroup.TicketNames
import Quasigroup.LocatedLayout

/-! The decoded name sets coincide with the source sets used to define the two growth operations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
open ZScale
variable {z : ℕ} {A : Finset H.Orbits} {r : H.Slow z}
  (U : (data r).Output A Synthetic.veblenYoung)

theorem whole_ticket : layoutNames U = U.names := by
  ext i
  rw [layoutNames,Layout.in_names]
  constructor
  · intro a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    obtain ⟨x,rfl⟩ := (U.base _).onto j
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  exact mem_image.mpr ⟨(U.base _).index x,mem_univ _,rfl⟩

theorem one_ticket (x : ↥U.extension) : blockNames U x = U.portion (valid r) x := by
  ext i
  rw [blockNames,Layout.in_portion]
  constructor
  · intro a
    obtain ⟨j,v,rfl⟩ := mem_image.mp a
    obtain ⟨y,w,e⟩ := (U.base _).hit.mp v
    subst j
    exact ⟨y,w,rfl⟩
  rintro ⟨y,w,rfl⟩
  exact mem_image.mpr ⟨(U.base _).index y,(U.base _).hit.mpr ⟨y,w,rfl⟩,rfl⟩

end Stage

end QIso.Geometry

