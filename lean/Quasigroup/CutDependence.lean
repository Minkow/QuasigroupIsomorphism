import Quasigroup.CutBoundaries
import Quasigroup.PerfectLifts

/-! A nonindependent pair on a normal subgroup forces centrality even in the larger group. No pair map is assumed to be faithful, and trivial rows are allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

def Component (X : Type v) [Group X] := Subsingleton X ∨ Quasi X

namespace Component

theorem perfect (t : Component W) : Perfect (⊤ : Subgroup W) := by
  rcases t with s|q
  · exact top_unique (fun x _ => Subsingleton.elim (1 : W) x ▸ one_mem _)
  exact q.perfect

theorem central (q : Component W) {Y : Subgroup W} (n : Y.Normal) (e : Y ≠ ⊤) :
    Y ≤ center W := by
  intro x h
  rcases q with s|q
  · exact mem_center_iff.mpr (fun _ => Subsingleton.elim _ _)
  by_contra nc
  exact e (q.generate n h nc)

end Component

theorem onto_of_map (h : H.map f = ⊤) : Function.Surjective f := by
  intro x
  obtain ⟨g,_,e⟩ := mem_map.mp (h.symm ▸ mem_top x)
  exact ⟨g,e⟩

theorem central_step [H.Normal] (q : Component W) (sur : H.map f = ⊤)
    (nm : U.Normal) (small : (H ⊓ U).map f ≠ ⊤)
    (step : ⁅H,V⁆ ≤ U) : V.map f ≤ center W := by
  have norm : ((H ⊓ U).map f).Normal :=
    (inferInstance : (H ⊓ U).Normal).map _ (onto_of_map sur)
  apply central_iff.mp
  apply twice q.perfect _ (central_iff.mpr (q.central norm small))
  rw [←sur,←map_commutator]
  exact map_mono (le_inf (commutator_le_left _ _) step)

end QIso.Cut

