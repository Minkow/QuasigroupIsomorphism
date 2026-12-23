import Quasigroup.DiagonalActionMerge

/-! Restore only the determinant of the coordinate named by an exit. The same identity holds on the contragredient space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open Energy Concentration
variable {R : Changes A → Prop}

def denormal (t : Label I) (r : (ZMod (A t.1).p)ˣ) : AddAut (axis A t).V :=
  orientedAction (A t.1) t.2 (stretch (A t.1) r)

def reduced (R : Changes A → Prop) (g : Changes A) :=
  ∃ f : Changes A, R f ∧ g = normalize A f

theorem localize {t : Label I} {y : AddAut (axis A t).V} (hy : images A R t y) :
    ∃ (r : (ZMod (A t.1).p)ˣ) (v : AddAut (axis A t).V),
      images A (reduced A R) t v ∧ y = denormal A t r * v := by
  obtain ⟨f,u,rfl⟩ := hy
  refine ⟨determinant A f t.1,_,⟨normalize A f,⟨f,u,rfl⟩,rfl⟩,?_⟩
  have e : f t.1 = representative A (determinant A f) t.1 * normalize A f t.1 :=
    congrFun (mul_inv_cancel_left (representative A (determinant A f)) f).symm t.1
  exact (congrArg (orientedAction (A t.1) t.2) e).trans (map_mul _ _ _)

theorem sub_mul (f g : AddAut B.V) (L : Submodule (ZMod B.p) B.V) :
    subImage B.p (f*g) L = subImage B.p f (subImage B.p g L) := by
  have e : Median.transport (f*g) L.toAddSubgroup =
      Median.transport f (Median.transport g L.toAddSubgroup) := by
    rw [Median.transport,Median.transport,Median.transport,AddSubgroup.map_map]
    rfl
  exact congrArg (AddSubgroup.toZModSubmodule B.p) e

theorem scalar_count : Fintype.card (ZMod B.p)ˣ ≤ B.p := by
  have e := Fintype.card_le_of_injective Units.val (Units.val_injective (α := ZMod B.p))
  rwa [ZMod.card] at e

def expand {Y : Type t} [DecidableEq Y] (t : Label I) (L : Finset Y)
    (move : AddAut (axis A t).V → Y → Y) :=
  ((univ : Finset (ZMod (A t.1).p)ˣ) ×ˢ L).image fun p => move (denormal A t p.1) p.2

theorem expand_limit {Y : Type t} [DecidableEq Y] (t : Label I) (L : Finset Y)
    (move : AddAut (axis A t).V → Y → Y) :
    num (expand A t L move) ≤ (A t.1).p * num L := by
  unfold num
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  refine card_image_le.trans ?_
  rw [card_product,card_univ]
  exact Nat.mul_le_mul_right _ (scalar_count _)

end QIso.DiagonalAction

