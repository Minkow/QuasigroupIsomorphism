import Supplement.Primitive.Shuffle
import Supplement.Primitive.Stabilizer

/-!
# Local actions of the kernel

An element fixing all the kernels induces automorphisms on all
simple quotients. Each local action contains the inner group, and
preserves the projection of a point stabilizer up to conjugacy.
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

theorem induced (i : Fin D.r) (g : D.shuffle.ker) :
    ∃ e : MulAut T, ∀ y : M, e (D.f i y) = D.f i (conjugate M g.val y) := by
  let s := D.f i
  let p (a : D.shuffle.ker) := s.comp (conjugate M a.val).toMonoidHom
  have v (a : D.shuffle.ker) : s.ker ≤ (p a).ker := fun y h => (D.fixed a i y).mp h
  obtain ⟨e,h⟩ := descend (p g) s (D.sur i) (v g)
  obtain ⟨l,t⟩ := descend (p g⁻¹) s (D.sur i) (v g⁻¹)
  have w (y : M) : l (s y) = s (conjugate M g.val⁻¹ y) := t y
  have u (y : M) : e (s y) = s (conjugate M g.val y) := h y
  refine ⟨MulEquiv.ofBijective e ⟨Function.LeftInverse.injective (g := l) ?_,
    Function.RightInverse.surjective (g := l) ?_⟩,u⟩
  · intro a
    obtain ⟨y,rfl⟩ := (show Function.Surjective s from D.sur i) a
    rw [u,w,map_inv,MulAut.inv_apply_self]
  intro a
  obtain ⟨y,rfl⟩ := (show Function.Surjective s from D.sur i) a
  rw [w,u,map_inv,MulAut.apply_inv_self]

def act (i : Fin D.r) : D.shuffle.ker →* MulAut T where
  toFun g := (D.induced i g).choose
  map_one' := by
    apply MulEquiv.ext
    intro a
    obtain ⟨b,rfl⟩ := D.sur i a
    rw [(D.induced i 1).choose_spec,Subgroup.coe_one,map_one,MulAut.one_apply,MulAut.one_apply]
  map_mul' g h := by
    apply MulEquiv.ext
    intro a
    obtain ⟨b,rfl⟩ := D.sur i a
    rw [(D.induced i (g*h)).choose_spec,Subgroup.coe_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,
      (D.induced i h).choose_spec,(D.induced i g).choose_spec]

theorem act_apply (i : Fin D.r) (g : D.shuffle.ker) (y : M) :
    D.act i g (D.f i y) = D.f i (conjugate M g.val y) :=
  (D.induced i g).choose_spec y

theorem inner_action (i : Fin D.r) (b : M) :
    D.act i (Subgroup.inclusion D.kernel_contains b) = MulAut.conj (D.f i b) := by
  apply MulEquiv.ext
  intro a
  obtain ⟨y,rfl⟩ := D.sur i a
  rw [D.act_apply]
  change D.f i (b*y*b⁻¹) = D.f i b * D.f i y * (D.f i b)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem inner_mem (i : Fin D.r) (a : T) : MulAut.conj a ∈ (D.act i).range := by
  obtain ⟨b,rfl⟩ := D.sur i a
  exact ⟨_,D.inner_action i b⟩

theorem local_stable (i : Fin D.r) (g : D.shuffle.ker) (p : g.val • x = x)
    {u : T} (h : u ∈ viewed q x) : D.act i g u ∈ viewed q x := by
  rw [←D.projection i] at h ⊢
  obtain ⟨a,t,rfl⟩ := h
  exact ⟨_,conj_fixes p t,(D.act_apply i g a).symm⟩

theorem detects [IsSimpleGroup T] (faith : Function.Injective (conjugate M)) :
    Function.Injective (fun g : D.shuffle.ker => fun i => D.act i g) := by
  intro a b e
  apply Subtype.ext
  apply faith
  apply MulEquiv.ext
  intro y
  apply D.injective
  funext i
  exact ((D.act_apply i a y).symm.trans (DFunLike.congr_fun (congrFun e i) (D.f i y))).trans
    (D.act_apply i b y)

end Rows

end QIso.Supplement.Primitive
