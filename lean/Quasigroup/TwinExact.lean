import Quasigroup.TwinDifference

/-! A compatible lift is automatically present as an exact graph.
The graph is also exactly the derived subgroup, with no residual center. -/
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

variable {T} {e : A ≃* B} (a : T.Aligned e)

theorem derived_full (T : Pair G A B) (p : Quasi A) :
    (⁅(⊤ : Subgroup G),⊤⁆ : Subgroup G).map T.x = ⊤ := by
  rw [map_commutator,map_top_of_surjective _ T.left,p.perfect]

theorem Aligned.unique {g h : G} (x : g ∈ a.exactPair) (y : h ∈ a.exactPair)
    (eq : T.x g = T.x h) : g = h := by
  apply T.ext eq
  rw [← (a.mem _).mp x,← (a.mem _).mp y,eq]

theorem Aligned.is_derived (p : Quasi A) : a.exactPair = ⁅(⊤ : Subgroup G),⊤⁆ := by
  apply le_antisymm _ a.derived
  intro g hg
  obtain ⟨h,hh,d⟩ := mem_map.mp
    (show T.x g ∈ (⁅(⊤ : Subgroup G),⊤⁆ : Subgroup G).map T.x by
      rw [T.derived_full p]; trivial)
  exact (a.unique (a.derived hh) hg d) ▸ hh

def Aligned.equiv (p : Quasi A) : a.exactPair ≃* A :=
  MulEquiv.ofBijective (T.x.comp a.exactPair.subtype) ⟨fun g h d =>
    Subtype.ext (a.unique g.property h.property d),by
    intro x
    obtain ⟨g,h,e⟩ := mem_map.mp (show x ∈ a.exactPair.map T.x by
      rw [a.is_derived p,T.derived_full p]; trivial)
    exact ⟨⟨g,h⟩,e⟩⟩

theorem Aligned.transport (p : Quasi A) (g : a.exactPair) :
    T.x g.val = a.equiv p g ∧ T.y g.val = e (a.equiv p g) :=
  ⟨rfl,((a.mem _).mp g.property).symm⟩

end Pair

end QIso.Twins
