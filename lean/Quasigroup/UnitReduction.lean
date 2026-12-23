import Quasigroup.NormAction
import Quasigroup.QuotientScalars

/-! Reduction modulo the square-zero layer. Two units have the
same image precisely when they differ by one elementary correction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

def reduce : Rˣ →* L.J.ringCon.Quotientˣ :=
  Units.map L.J.ringCon.mk'.toMonoidHom

theorem congruent (x y : Rˣ) : L.reduce x = L.reduce y ↔ (x:R) - y ∈ L.J := by
  rw [← L.J.rel_iff,← L.J.ringCon.eq]
  exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

theorem trivial (x : Rˣ) : L.reduce x = 1 ↔ (x:R) - 1 ∈ L.J := by
  rw [← map_one L.reduce,L.congruent,Units.val_one]

theorem bump_reduce (y : R) (hy : y ∈ L.J) : L.reduce (L.bump y hy) = 1 := by
  rw [L.trivial]
  change 1+y-1 ∈ L.J
  rwa [add_sub_cancel_left]

theorem pure (x : Rˣ) : L.reduce x = 1 ↔ ∃ y, ∃ hy : y ∈ L.J, L.bump y hy = x := by
  constructor
  · intro h
    refine ⟨_,(L.trivial x).mp h,Units.ext ?_⟩
    change 1+((x:R)-1) = (x:R)
    abel
  rintro ⟨y,hy,rfl⟩
  exact L.bump_reduce _ _

theorem fiber (x g : Rˣ) : L.reduce x = L.reduce g ↔
    ∃ y, ∃ hy : y ∈ L.J, L.bump y hy * g = x := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,L.pure]
  exact exists_congr fun _ => exists_congr fun _ => eq_mul_inv_iff_mul_eq

theorem exact_image (g : Rˣ) : L.reduce g ∈ (exactGroup R).map L.reduce ↔
    L.cls (norm g⁻¹ - 1) = 0 := by
  rw [← at_identity, L.obstruction]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨y,hy,rfl⟩ := (L.fiber x g).mp eq
    exact ⟨y,hy,hx⟩
  rintro ⟨y,hy,h⟩
  exact ⟨_,h,(L.fiber _ _).mpr ⟨y,hy,rfl⟩⟩

theorem approx_of_exact_image (g : Rˣ) (h : L.reduce g ∈ (exactGroup R).map L.reduce) :
    g ∈ L.approx := by
  obtain ⟨y,hy,e⟩ := (L.cls_zero _).mp ((L.exact_image g).mp h)
  have b : g⁻¹ ∈ L.approx := by
    change norm g⁻¹ - 1 ∈ L.J
    rw [e]
    exact L.J.add_mem hy (L.stable hy)
  simpa only [inv_inv] using L.approx.inv_mem b

theorem complete (x : Rˣ) (h : R) (ok : norm x - h ∈ L.J) (hs : star h = h) :
    (∃ g, (L.centered (L.origin x h ok hs)).error g = - L.origin x h ok hs) ↔
      ∃ y, norm y = h := by
  constructor
  · rintro ⟨g,t⟩
    obtain ⟨y,hy,b⟩ := (L.test x h ok hs g).mp t
    exact ⟨_,b⟩
  rintro ⟨y,hy⟩
  have mem := (L.level h x ok y).mp (by rw [hy,sub_self]; exact L.J.zero_mem)
  refine ⟨⟨_,mem⟩,(L.test x h ok hs _).mpr ⟨0,L.J.zero_mem,?_⟩⟩
  have one : L.bump 0 L.J.zero_mem = 1 := Units.ext (add_zero 1)
  change norm (_ * (y*x⁻¹*x)) = h
  rw [one,one_mul,inv_mul_cancel_right,hy]

end QIso.Congruence.Layer
