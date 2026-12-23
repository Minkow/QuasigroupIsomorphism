import Quasigroup.NameLiftPath

/-! Position actions are closed under products, disjoint unions, unchanged tags and restrictions to a returned subcoset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000
variable {b : Range G}

namespace Range.Way
variable (F : b.Way I J) (D : b.Way X Y)

def prod : b.Way (I × X) (J × Y) where
  map g p := prodCongr (F.map g p) (D.map g p)
  triple p q s u e x :=
    Prod.ext (F.triple p q s u e x.1) (D.triple p q s u e x.2)

def sum : b.Way (I ⊕ X) (J ⊕ Y) where
  map g p := sumCongr (F.map g p) (D.map g p)
  triple p q s u e x := by
    cases x with
    | inl i => exact congrArg Sum.inl (F.triple p q s u e i)
    | inr i => exact congrArg Sum.inr (D.triple p q s u e i)

def tag (T : Type) : b.Way (T × I) (T × J) where
  map g p := prodCongr (Equiv.refl T) (F.map g p)
  triple p q s u e x := Prod.ext rfl (F.triple p q s u e x.2)

def fixed (T : Type u) : b.Way T T where
  map _ _ := Equiv.refl _
  triple _ _ _ _ _ _ := rfl

def change (i : X ≃ I) (j : J ≃ Y) : b.Way X Y where
  map g p := (i.trans (F.map g p)).trans j
  triple p q s u e x := by
    simp only [trans_apply,symm_trans_apply,apply_symm_apply,symm_apply_apply]
    exact congrArg j (F.triple p q s u e (i x))

def restrict {a : Range G} (h : ∀ g, a.has g → b.has g) : a.Way I J where
  map g p := F.map g (h g p)
  triple p q s u e x := F.triple (h _ p) (h _ q) (h _ s) (h _ u) e x

end Range.Way

end QIso.NameLift

