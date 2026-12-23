import Quasigroup.Rectangular
import Mathlib.Algebra.Module.Pi

/-! Single-block endomorphisms of a dependent product. The
endomorphisms may be additive without being linear over the
matrix field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

abbrev Blocks (B : I → Type w) := ∀ i, B i
abbrev Maps (B : I → Type w) [∀ i, AddCommGroup (B i)] := AddMonoid.End (Blocks B)

def corner (i j : I) (X : B j →+ B i) : Maps B :=
  (AddMonoidHom.single B i).comp (X.comp (Pi.evalAddMonoidHom B j))

theorem corner_value (X : B j →+ B i) (v : Blocks B) :
    corner i j X v = Pi.single i (X (v j)) := rfl

def extract (i j : I) (f : Maps B) : B j →+ B i :=
  (Pi.evalAddMonoidHom B i).comp (f.comp (AddMonoidHom.single B j))

theorem extract_corner (X : B j →+ B i) : extract i j (corner i j X) = X := by
  ext x
  change Pi.single i (X (Pi.single j x j)) i = _
  rw [Pi.single_eq_same,Pi.single_eq_same]

theorem corner_injective (i j : I) :
    Function.Injective (fun X : B j →+ B i => corner i j X) :=
  Function.LeftInverse.injective (fun x => extract_corner x :
    Function.LeftInverse (fun f : Maps B => extract i j f) _)

theorem corner_add (X Y : B j →+ B i) :
    corner i j (X+Y) = corner i j X + corner i j Y := by
  apply DFunLike.ext
  intro v
  change Pi.single i (X (v j)+Y (v j)) = Pi.single i (X (v j)) + Pi.single i (Y (v j))
  exact Pi.single_add _ _ _

theorem corner_sub (X Y : B j →+ B i) :
    corner i j (X-Y) = corner i j X - corner i j Y := by
  apply DFunLike.ext
  intro v
  exact map_sub (AddMonoidHom.single B i) (X (v j)) (Y (v j))

theorem corner_zero (i j : I) : corner (B := B) i j 0 = 0 := by
  apply DFunLike.ext
  intro v
  exact Pi.single_zero i

theorem miss (X : B j →+ B i) (Y : B l →+ B k) (h : j ≠ k) :
    corner i j X * corner k l Y = 0 := by
  apply DFunLike.ext
  intro v
  change Pi.single i (X (Pi.single k (Y (v l)) j)) = 0
  rw [Pi.single_eq_of_ne h,map_zero,Pi.single_zero]

theorem hit (X : B j →+ B i) (Y : B k →+ B j) :
    corner i j X * corner j k Y = corner i k (X.comp Y) := by
  apply DFunLike.ext
  intro v
  change Pi.single i (X (Pi.single j (Y (v k)) j)) = _
  rw [Pi.single_eq_same]
  rfl

def diag (Z : ∀ i, B i →+ B i) : Maps B :=
  AddMonoidHom.mk' (fun x i => Z i (x i)) (fun x y => funext (fun i => map_add _ (x i) (y i)))

theorem diag_left (Z : ∀ i, B i →+ B i) (X : B j →+ B i) :
    diag Z * corner i j X = corner i j ((Z i).comp X) := by
  apply DFunLike.ext
  intro v
  funext k
  change Z k (Pi.single i (X (v j)) k) = Pi.single i (Z i (X (v j))) k
  by_cases h : k = i
  · subst k
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem diag_right (Z : ∀ i, B i →+ B i) (X : B j →+ B i) :
    corner i j X * diag Z = corner i j (X.comp (Z j)) := rfl

end QIso.BlockTest
