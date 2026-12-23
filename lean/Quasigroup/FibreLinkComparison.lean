import Quasigroup.FibreLinkRecords

/-! An arbitrary comparison of tagged records reduces to a single entry query with translated representative and conjugated generators. The orientation is that of a left coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix

abbrev Query (G I J : Type u) := G → List G → I → J → Schreier.State G
variable (R : Matrix G I J) (T : Query G I J)

def Sound := ∀ r L i j, (reply (T r L i j)).Correct
  (fun g => g ∈ coset r (groupOf L) ∧ R.edge i j g)

namespace Anchors
variable {R} (a : R.Anchors)

def adjust (y : I ⊕ J) := a.rep y * (a.out (a.index y))⁻¹

theorem allows (x y : I ⊕ J) (g : G) :
    a.relation.allows x y g ↔
      R.edge (a.index x) (a.col (a.index y)) (change (a.rep x) (a.adjust y) g) := by
  change R.edge _ _ (a.out _ * change _ _ g) ↔ _
  rw [adjust,change,change,mul_inv_rev,inv_inv,mul_assoc]

def compare (r : G) (L : List G) (x y : I ⊕ J) :=
  changeState (a.rep x)⁻¹ (a.adjust y)⁻¹ (T (change (a.rep x) (a.adjust y) r)
    (changeList (a.rep x) L) (a.index x) (a.col (a.index y)))

theorem valid (h : R.Sound T) : a.relation.Correct (a.compare T) := by
  intro r L x y g
  dsimp only
  rw [a.allows,compare,change_result,←h]
  exact and_congr (change_coset _ _ _ _ _).symm Iff.rfl

end Anchors
end Matrix
end QIso.FibreLink

