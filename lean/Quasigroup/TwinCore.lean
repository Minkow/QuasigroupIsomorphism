import Quasigroup.TwinExact
import Quasigroup.PerfectResidue

/-! A subdirect subgroup of the derived group determines the only possible lift of a graph of simple quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


open Separation
variable {J : Type i} [Group J] {T : Pair G A B}
namespace Pair

structure Core (T : Pair G A B) (J : Type i) [Group J] where
  inc : J →* G
  inj : Function.Injective inc
  inside : ∀ g, inc g ∈ (⁅(⊤ : Subgroup G),⊤⁆ : Subgroup G)
  left : Function.Surjective (T.x.comp inc)
  right : Function.Surjective (T.y.comp inc)

namespace Core
variable (C : T.Core J) (p : Quasi A) (q : Quasi B) (bad : ¬ T.Full)

abbrev X := T.x.comp C.inc
abbrev Y := T.y.comp C.inc
abbrev graphMap := T.graph p q bad

theorem consistent {e : A ≃* B} (h : Lifts (graphMap p q bad) e) (g : J) :
    e (C.X g) = C.Y g :=
  let a := T.align p q bad h
  (a.mem _).mp (a.derived (C.inside g))

theorem mono {e : A ≃* B} (h : Lifts (graphMap p q bad) e) :
    Function.Injective C.X ∧ Function.Injective C.Y := by
  have eq (g j : J) : C.X g = C.X j ↔ C.Y g = C.Y j := by
    rw [←C.consistent p q bad h,←C.consistent p q bad h,e.injective.eq_iff]
  exact ⟨fun g j d => C.inj (T.ext d ((eq g j).mp d)),
    fun g j d => C.inj (T.ext ((eq g j).mpr d) d)⟩

theorem lifts_of {e : A ≃* B} (h : ∀ g, e (C.X g) = C.Y g) : Lifts (graphMap p q bad) e := by
  intro a
  obtain ⟨g,rfl⟩ := C.left a
  rw [show e ((T.x.comp C.inc) g) = _ from h g]
  exact T.graph_eq p q bad (C.inc g)

include C in
theorem unique {e e' : A ≃* B} (h : Lifts (graphMap p q bad) e)
    (k : Lifts (graphMap p q bad) e') : e = e' := by
  ext a
  obtain ⟨g,rfl⟩ := C.left a
  exact (C.consistent p q bad h g).trans (C.consistent p q bad k g).symm

end Core
end Pair

end QIso.Twins
