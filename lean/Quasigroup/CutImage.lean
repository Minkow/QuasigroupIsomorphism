import Quasigroup.CutLeast

/-! Normal steps survive images and inverse images. In particular every projection, including one which is not onto the ambient group, commutes with taking the residual. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable [Finite G]

theorem Peel.image (h : Peel m H U) (f : G →* W) : Peel m (H.map f) (U.map f) := by
  induction h with
  | @link H U le norm bill =>
    refine .link (map_mono le) (norm.map f) (bill.imp (derive_map f) ?_)
    intro t
    rw [←relIndex_comap (U.map f)]
    exact (relIndex_le_of_le_left (le_comap_map f U) (index_ne _ _)).trans t
  | join _ _ h k => exact h.join k

theorem Peel.pull (h : Peel m H U) (f : W →* G) : Peel m (H.comap f) (U.comap f) := by
  induction h with
  | @link H U le norm bill =>
    refine .link (comap_mono le) (norm.comap f) (bill.imp (derive_comap f) ?_)
    intro t
    rw [relIndex_comap]
    exact (relIndex_le_of_le_right (map_comap_le f H) (index_ne _ _)).trans t
  | join _ _ h k => exact h.join k

variable [Finite W]

theorem project (m : ℕ) (H : Subgroup G) (f : G →* W) :
    (residual m H).map f = residual m (H.map f) := by
  apply le_antisymm _ ((attained m H).image f).contains
  have t := (attained m (H.map f)).pull f
  exact map_le_iff_le_comap.mpr ((t.restrict (le_comap_map f H)).contains.trans inf_le_left)

theorem project_top (m : ℕ) (sur : Function.Surjective f) :
    (residual m (⊤ : Subgroup G)).map f = residual m (⊤ : Subgroup W) := by
  rw [project,map_top_of_surjective _ sur]

end QIso.Cut

