import Quasigroup.DerivedList
import Quasigroup.IsolationSweep
import Quasigroup.SiftMemo
import Quasigroup.SiftProjection

/-! Lifting a single derived step. The intermediate group may not be normal. Only normality of its derived subgroup in the quotient is used. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Isolation
universe u v w t
variable {G : Type u} [Group G] {W : Type v} [Group W] {π : G →* W}
  {H : Subgroup W} {T K S : List G} {n q m b : ℕ}
set_option maxHeartbeats 400000

def seeds (T K : List G) := NormalList.pairs T ++ K

theorem lifted_derived (onto : Function.Surjective π) (H : Subgroup W) :
    ⁅H.comap π,H.comap π⁆ ⊔ π.ker = ⁅H,H⁆.comap π := by
  rw [←comap_map_eq, map_commutator, map_comap_eq_self_of_surjective onto]

theorem seeds_exact (onto : Function.Surjective π) (J : groupOf T = H.comap π)
    (ker : groupOf K = π.ker) [⁅H,H⁆.Normal] :
    normalClosure {g | g ∈ seeds T K} = ⁅H,H⁆.comap π := by
  have a : ⁅groupOf T,groupOf T⁆ ⊔ groupOf K = ⁅H,H⁆.comap π := by
    rw [J,ker,lifted_derived onto]
  refine le_antisymm (normalClosure_le_normal ?_) (a ▸ ?_)
  · intro g h
    rw [←a]
    rcases List.mem_append.mp h with p|k
    · apply le_sup_left (b := groupOf K)
      obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp p
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      exact commutator_mem_commutator (subset_closure hx) (subset_closure hy)
    · exact le_sup_right (a := ⁅groupOf T,groupOf T⁆) (subset_closure k)
  · refine sup_le (NormalList.inside _ ?_) ((Subgroup.closure_le _).mpr ?_)
    · exact fun _ m => subset_normalClosure (List.mem_append_left _ m)
    · intro g m
      exact subset_normalClosure (List.mem_append_right _ m)

theorem seeds_length (T K : List G) : (seeds T K).length = T.length^2 + K.length := by
  rw [seeds,List.length_append,NormalList.pair_count]

end QIso.SmallMove

