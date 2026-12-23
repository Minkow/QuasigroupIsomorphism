import Quasigroup.ApproximateNorm
import Quasigroup.Cocycle

/-! A concrete affine action of approximate isometries. Its linear
part is the inverse unit acting on the right. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

instance : DistribMulAction L.approx L.space where
  smul g q := L.right ((g.val⁻¹ : Rˣ) : R) q
  one_smul q := by
    change L.right (((1:Rˣ)⁻¹ : Rˣ):R) q = q
    rw [inv_one,Units.val_one]
    exact one_smul Rᵐᵒᵖ q
  mul_smul g h q := by
    change L.right (((g.val*h.val)⁻¹ : Rˣ):R) q = _
    rw [mul_inv_rev,Units.val_mul,L.right_mul]
    rfl
  smul_add _ _ _ := L.right_add _ _ _
  smul_zero g := by
    change (op ((g.val⁻¹ : Rˣ) : R)) • (0 : L.space) = 0
    rw [smul_zero]

def move (g : L.approx) : L.space :=
  L.point (norm g.val⁻¹ - 1) (L.approx.inv_mem g.property)
    (by rw [star_sub,norm_self,star_one])

theorem translate (g : L.approx) (x : Rˣ) (h : R) (q : L.space)
    (v : L.cls (defect x h) = q.val) :
    L.cls (defect (g.val*x) h) = (L.move g + g • q).val := by
  change _ = (L.move g).val + (L.right _ q).val
  rw [L.affine,L.act _ _ _ v,add_comm]
  rfl

theorem at_identity (g : Rˣ) : defect g 1 = norm g⁻¹ - 1 := by
  simp only [defect,sandwich,norm,mul_one]

theorem cocycle (a b : L.approx) : L.move (a*b) = L.move a + a • L.move b := by
  apply Subtype.ext
  have t : L.cls (defect b.val 1) = (L.move b).val := by rw [at_identity]; rfl
  have k := L.translate a b.val 1 (L.move b) t
  rw [at_identity] at k
  exact k

def centered (q : L.space) : Gluing.Patch L.approx L.space where
  legal g z := L.move g + g • q - q = z
  unique _ := ⟨_,rfl,fun _ h => h.symm⟩
  combine a b _ _ h k := by
    rw [← h,← k,L.cocycle,mul_smul,smul_sub,smul_add]
    abel

theorem centered_eq (q : L.space) (g : L.approx) :
    (L.centered q).error g = L.move g + g • q - q :=
  (show L.move g + g • q - q = (L.centered q).error g from (L.centered q).fixes g).symm

def origin (x : Rˣ) (h : R) (ok : norm x - h ∈ L.J) (hs : star h = h) : L.space :=
  L.point (defect x h) ((L.valid _ _).mpr ok) (fixed x hs)

theorem test (x : Rˣ) (h : R) (ok : norm x - h ∈ L.J) (hs : star h = h) (g : L.approx) :
    (L.centered (L.origin x h ok hs)).error g = - L.origin x h ok hs ↔
      ∃ y, ∃ hy : y ∈ L.J, norm (L.bump y hy * (g.val*x)) = h := by
  rw [← L.obstruction,L.translate g x h (L.origin x h ok hs) rfl,L.centered_eq]
  constructor
  · intro e
    rw [sub_eq_iff_eq_add.mp e,neg_add_cancel]
    rfl
  intro e
  rw [Subtype.ext (a2 := (0 : ↥L.space)) e,zero_sub]

end QIso.Congruence.Layer
