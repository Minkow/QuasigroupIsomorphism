import Supplement.Primitive.Rows

/-!
# Permutation of the distinct kernels

We use inverse conjugation in the defining equation. This makes
the permutation action a homomorphism in the original order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}
namespace Rows
variable (D : Rows q x)

theorem permutes (g : G) (i : Fin D.r) :
    ∃ j, ∀ y : M, y ∈ (D.f j).ker ↔ conjugate M g⁻¹ y ∈ (D.f i).ker := by
  obtain ⟨j,e⟩ := D.covers (D.pick i * g⁻¹)
  refine ⟨j,fun y => ?_⟩
  rw [f,e,MonoidHom.mem_ker,row_mul,MonoidHom.mem_ker]
  rfl

def place (g : G) (i : Fin D.r) := (D.permutes g i).choose

theorem place_mem (g : G) (i : Fin D.r) (y : M) :
    y ∈ (D.f (D.place g i)).ker ↔ conjugate M g⁻¹ y ∈ (D.f i).ker :=
  (D.permutes g i).choose_spec _

theorem place_one (i : Fin D.r) : D.place 1 i = i := by
  apply D.distinct
  apply SetLike.ext
  intro y
  change y ∈ (D.f (D.place 1 i)).ker ↔ y ∈ (D.f i).ker
  rw [D.place_mem,inv_one,map_one,MulAut.one_apply]

theorem place_mul (g h : G) (i : Fin D.r) : D.place (g*h) i = D.place g (D.place h i) := by
  apply D.distinct
  apply SetLike.ext
  intro y
  change y ∈ (D.f (D.place (g*h) i)).ker ↔ y ∈ (D.f (D.place g (D.place h i))).ker
  rw [D.place_mem,D.place_mem,D.place_mem,mul_inv_rev,map_mul,MulAut.mul_apply]

def shuffle : G →* Perm (Fin D.r) where
  toFun g := {
    toFun := D.place g
    invFun := D.place g⁻¹
    left_inv i := by rw [←D.place_mul,inv_mul_cancel,D.place_one]
    right_inv i := by rw [←D.place_mul,mul_inv_cancel,D.place_one]
  }
  map_one' := Equiv.ext D.place_one
  map_mul' g h := Equiv.ext (D.place_mul g h)

theorem shuffle_mem (g : G) (i : Fin D.r) (y : M) :
    y ∈ (D.f (D.shuffle g i)).ker ↔ conjugate M g⁻¹ y ∈ (D.f i).ker := D.place_mem g i y

theorem fixed (g : D.shuffle.ker) (i : Fin D.r) (y : M) :
    y ∈ (D.f i).ker ↔ conjugate M g.val y ∈ (D.f i).ker := by
  have t := D.shuffle_mem g.val⁻¹ i y
  rwa [inv_inv,map_inv,MonoidHom.mem_ker.mp g.property,inv_one,Perm.one_apply] at t

theorem kernel_contains : M ≤ D.shuffle.ker := by
  intro g m
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  apply D.distinct
  apply SetLike.ext
  intro y
  change y ∈ (D.f (D.shuffle g i)).ker ↔ y ∈ (D.f i).ker
  rw [D.shuffle_mem]
  exact (mem_normalizer_iff.mp ((normalizer_eq_top (D.f i).ker).symm ▸
    (mem_top (⟨g,m⟩⁻¹ : M))) y).symm

end Rows

end QIso.Supplement.Primitive
