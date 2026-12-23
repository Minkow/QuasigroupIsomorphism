import Quasigroup.CutBundleProduct
import Quasigroup.CutReduced

/-! The retained subgroup is a genuine direct product of quasisimple groups. The proof uses simultaneous images, so it also handles incomparable central quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} (B : I → Block.{u,v} G m)

variable [Finite G] (t : Separates B)

variable {J : Finset I} (e : Choice (read B) J)

theorem perfect_group (m : ℕ) (H : Subgroup G) :
    Perfect (⊤ : Subgroup (residual m H)) := by
  apply Subgroup.map_injective (residual m H).subtype_injective
  rw [map_commutator,←MonoidHom.range_eq_map,range_subtype]
  exact perfect m H

def intrinsic (t : Separates B) (e : Choice (read B) J) :
    residual m (⊤ : Subgroup G) ≃* ∀ j : J, Bundle (read B) j.val :=
  decomposition (read B) (fun i => (B i).type) (read_sur B) (perfect_group _ _)
    (read_sep B t) e

include e in
theorem genuine (j : J) : Quasi (Bundle (read B) j.val) :=
  bundle_simple _ (fun i => (B i).type) (read_sur B) (perfect_group _ _) (e.live _ j.property)

include t e in
theorem original_action (i : I) (j : J) (a : scalar (read B) i = scalar (read B) j.val)
    (x : residual m (⊤ : Subgroup G)) :
    (evaluate (read B) j.val i a (intrinsic B t e x j)).val = (B i).view x.val :=
  rfl

end QIso.Cut

