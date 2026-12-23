import Quasigroup.SliceLiftGrid

/-! Packing a uniform three-slot test into the actual coordinate system. No hypothesis on faithfulness of the subsequent map to the cover is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Planes.PlanarSL Matrix
universe u v w
variable {K : Type v} [Field K] {p m r l : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000
theorem layout (room : 6*r ≤ 4*m) : Fintype.card (Layout r (4*m-6*r)) = 4*m := by
  simp only [Layout,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

def pack (K : Type v) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (room : 6*r ≤ 4*m) :
    Trio p r →* Full K (Fin m) :=
  (Weighted.regroupSL K (layout room)).symm.toMonoidHom.comp (grid K p r (4*m-6*r))

theorem pack_injective [CharP K p] (room : 6*r ≤ 4*m) :
    Function.Injective (pack K p room) :=
  (Weighted.regroupSL K (layout room)).symm.injective.comp faithful

open Cross
variable {ι : Type u} (idx : Fin 3 → ι) (h : ι)
open scoped Classical in
def assigned (p r : ℕ) [Fact p.Prime] : Trio p r →* Trio p r where
  toFun g i := if idx i = h then g i else 1
  map_one' := by funext i; simp
  map_mul' := by
    intro g j
    funext i
    simp only [Pi.mul_apply]
    split <;> simp

open scoped Classical in
theorem assign_letter (a : Fin r) (i : Fin 3) :
    assigned idx h p r (letters (ZMod p) p a i) =
      if idx i = h then letters (ZMod p) p a i else 1 := by
  funext j
  change (if idx j = h then letters (ZMod p) p a i j else 1) = _
  by_cases x : j = i
  · subst j; split <;> rfl
  split <;> split <;> simp [letters,planeLetter,Pi.mulSingle_eq_of_ne x]

end QIso.SliceLift

