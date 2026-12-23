import Quasigroup.FibrePinMark

/-! Pass to the image of the projection. A section suffices to evaluate the action. Its failure to preserve products has no effect on the induced permutation of regions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
variable [Fintype I] [∀ i, Finite (K i)] (i : I)
variable (d : Detects D B) (m : D.Respects)
variable (s : FibreLift.Section π)

abbrev Slot := ↥(Set.range (region D B))

def slot : Slot D B := ⟨_,i,rfl⟩

theorem onto : Function.Surjective (slot D B) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

instance finite : Finite (Slot D B) := Finite.of_surjective _ (onto D B)

theorem bound : Nat.card (Slot D B) ≤ Nat.card I :=
  Nat.card_le_card_of_surjective _ (onto D B)

include d m in
theorem permutes (g : H) (X : Finset B.X) :
    X ∈ Set.range (region D B) ↔ (B.act g).finsetCongr X ∈ Set.range (region D B) := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,e⟩ := Route.target m g i
    exact ⟨j,((sent _ _ _ d _ _).mpr e).symm⟩
  rintro ⟨j,e⟩
  obtain ⟨i,h⟩ := Route.source m g j
  exact ⟨i,(B.act g).finsetCongr.injective (((sent _ _ _ d _ _).mpr h).trans e)⟩

def turn (y : π.range) : Perm (Slot D B) :=
  (B.act (s.lift y.val y.property)).finsetCongr.subtypeEquiv (permutes D B d m _)

theorem turn_iff (g : H) (j : I) :
    turn D B d m s (π.rangeRestrict g) (slot D B i) = slot D B j ↔ Route D g i j := by
  let u := s.lift (π g) (π.rangeRestrict g).property
  have e : π u = π g := s.right _ _
  rw [←Subtype.val_inj]
  change (B.act u).finsetCongr (region D B i) = region D B j ↔ _
  exact (sent D B i d u j).trans ⟨fun h => h.over e,fun h => h.over e.symm⟩

def action : π.range →* Perm (Slot D B) where
  toFun := turn D B d m s
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := onto D B x
    rw [←map_one π.rangeRestrict]
    exact (turn_iff D B i d m s 1 i).mpr fun x => by rw [map_one]; rfl
  map_mul' x y := by
    obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective x
    obtain ⟨h,rfl⟩ := π.rangeRestrict_surjective y
    apply Equiv.ext
    intro z
    obtain ⟨i,rfl⟩ := onto D B z
    obtain ⟨j,u⟩ := Route.target m h i
    obtain ⟨k,v⟩ := Route.target m g j
    rw [←map_mul,Perm.mul_apply,(turn_iff D B i d m s h j).mpr u,
      (turn_iff D B j d m s g k).mpr v]
    exact (turn_iff D B i d m s (g*h) k).mpr (u.comp v)

end QIso.FibrePin

