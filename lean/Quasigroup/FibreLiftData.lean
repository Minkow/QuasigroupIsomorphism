import Quasigroup.Cocycle
import Quasigroup.CosetRounds
import Quasigroup.CosetQuery

/-! Given a solver for a projected coset, recover the unprojected answer by lifting the representative and the translated generators. Only a single kernel list is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200

structure Data (π : H →* G) (P : Set H) where
  closed : Consistency.Closed P
  recover : (y : G) → y ∈ π '' P → H
  correct : ∀ y h, recover y h ∈ P ∧ π (recover y h) = y
  extra : (r : H) → r ∈ P → List H
  kernel : ∀ r h x, x ∈ groupOf (extra r h) ↔ r*x ∈ P ∧ π x = 1

variable (d : Data π P) {b : G} {T : List G} (e : π '' P = coset b (groupOf T))

include e in
theorem found : b ∈ π '' P := by
  rw [e]
  exact mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩

include e in
theorem translated (y : G) (h : y ∈ T) : b*y ∈ π '' P := by
  rw [e]
  exact mem_coset.mpr ⟨_,Subgroup.subset_closure h,rfl⟩

def rep := d.recover b (found e)

def keys : List H :=
  T.attach.map (fun y => (rep d e)⁻¹ * d.recover (b*y.val) (translated e _ y.property))

def all : List H :=
  keys d e ++ d.extra (rep d e) (d.correct _ (found e)).1

include e in
theorem count :
    (all d e).length = T.length + (d.extra (rep d e) (d.correct _ (found e)).1).length := by
  rw [all,List.length_append,keys,List.length_map,List.length_attach]

end QIso.FibreLift

