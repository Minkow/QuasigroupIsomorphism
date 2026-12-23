import Quasigroup.TwinProduct
import Quasigroup.PerfectLifts

/-! In a proper pair the preimages of the two centers coincide.
A commutator with one projection central lies in the opposite kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

namespace Pair
variable (T : Pair G A B)

open Separation.Extension

theorem center_step (q : Quasi A) (h : ¬ T.Full) :
    ((center B).comap T.y).map T.x ≤ center A := by
  apply central_iff.mp
  apply twice q.perfect _ (central_iff.mpr (T.central q h))
  apply commutator_le.mpr
  rintro a _ _ ⟨b,hb,rfl⟩
  obtain ⟨g,rfl⟩ := T.left a
  rw [← map_commutatorElement]
  apply mem_map_of_mem
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mem_center_iff.mp hb _

theorem centers (p : Quasi A) (q : Quasi B) (h : ¬ T.Full) (g : G) :
    T.x g ∈ center A ↔ T.y g ∈ center B :=
  ⟨fun x => T.flip.center_step q (fun t => h t.flip) ⟨g,x,rfl⟩,
    fun y => T.center_step p h ⟨g,y,rfl⟩⟩

def shadow {A : Type v} [Group A] (f : G →* A) : G →* (A ⧸ center A) :=
  (QuotientGroup.mk' (center A)).comp f

theorem shadow_onto {A : Type v} [Group A] {f : G →* A} (h : Function.Surjective f) :
    Function.Surjective (shadow f) := (QuotientGroup.mk'_surjective _).comp h

theorem shadow_ker (p : Quasi A) (q : Quasi B) (h : ¬ T.Full) :
    (shadow T.x).ker = (shadow T.y).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact (QuotientGroup.eq_one_iff (T.x g)).trans
    ((T.centers p q h g).trans (QuotientGroup.eq_one_iff (T.y g)).symm)

end Pair

end QIso.Twins
