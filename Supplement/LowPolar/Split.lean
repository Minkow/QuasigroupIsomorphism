import Supplement.PolarIndex.Plane
import Quasigroup.HyperbolicNorm

/-!
# Full hyperbolic rank in even dimension

A nontrivial involution supplies the last hyperbolic pair by
surjectivity of the norm. When the diagonal is identically zero
the last pair follows directly from regularity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Hyperbolic

theorem twisted_null (u : Twisted O.s) (d : 2 ≤ finrank K V) :
    ∃ x, x ≠ 0 ∧ O.N x = 0 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have m : O.marked = false := by
    by_contra! t
    obtain ⟨c,h⟩ := u
    exact h ((O.extra (by cases e : O.marked <;> simp_all)).1.identity c)
  by_contra! h
  letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,nx⟩ := exists_ne (0 : V)
  let f := O.B.right x
  have s := f.finrank_range_add_finrank_ker
  have l := (LinearMap.range f).finrank_le
  rw [finrank_self] at l
  letI := finrank_pos_iff.mp (show 0 < finrank K (LinearMap.ker f) by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : LinearMap.ker f)
  have r : O.B x y = 0 := LinearMap.mem_ker.mp y.property
  have ax := h _ nx
  have ay := h y (fun e => ny (Subtype.ext e))
  obtain ⟨a,na,b⟩ := norm_onto u (neg_ne_zero.mpr (div_ne_zero ay ax))
    (by rw [map_neg,O.ratio])
  have t : a • x + y.val ≠ 0 := by
    intro k
    have w := congrArg (O.B x) k
    rw [O.B.add,O.B.scale,r,add_zero,O.B.zero_right] at w
    exact ax (by rw [Model.N,m,if_neg (by decide)]; exact (mul_eq_zero.mp w).resolve_left na)
  apply h _ t
  rw [O.orthogonal (by rw [O.B.scale_left,r,mul_zero]),O.homogeneous,mul_comm _ a,b,
    neg_mul,div_mul_cancel₀ _ ax,neg_add_cancel]

def SplitCase (O : Model K V) := Twisted O.s ∨ ∀ x, O.N x = 0

theorem full_chart (u : SplitCase O) (n : ℕ) (d : 2*n ≤ finrank K V) : Nonempty (Chart O n) := by
  induction n generalizing V with
  | zero => exact ⟨blank O⟩
  | succ n ih =>
    have a : ∃ x, x ≠ 0 ∧ O.N x = 0 := by
      rcases u with t|t
      · exact twisted_null t (by omega)
      letI : FiniteDimensional K V := Module.Finite.of_finite
      letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
      obtain ⟨x,nx⟩ := exists_ne (0 : V)
      exact ⟨_,nx,t x⟩
    obtain ⟨x,nx,z⟩ := a
    obtain ⟨b,q⟩ := O.vanishes z
    obtain ⟨y,l⟩ := O.unit nx
    obtain ⟨c,f,g,r⟩ := O.adjust b q l
    let P : Pair O := ⟨x,_,b,g,f,q,r⟩
    have w : SplitCase P.residual := u.imp id fun h v => h v.val
    rw [P.rank] at d
    obtain ⟨C⟩ := ih w (by omega)
    exact ⟨Polar.step P C⟩

end QIso.Supplement.LowPolar
