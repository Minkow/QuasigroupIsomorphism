import Quasigroup.CornerScalar
import Quasigroup.CornerDiagonal
import Quasigroup.CornerRun

/-! On a small homogeneous layer it is enough to generate the
layer by the two single-axis fixed subgroups, for each pair of axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

structure Axes (B : Frame R I) (L : ℕ → AddSubgroup R) where
  t : I → R
  u : I → R
  z : I → ℤ
  valid : ∀ i, Rotation B i (t i) (u i) (z i)
  plus : ∀ i n, ∀ x ∈ L n, t i*x*u i ∈ L n
  minus : ∀ i n, ∀ x ∈ L n, u i*x*t i ∈ L n

namespace Axes
variable (d : Axes B L)

def fixed (i : I) (x : R) : Prop := d.t i*x*d.u i = x ∧ d.u i*x*d.t i = x

def Split (n : ℕ) : Prop :=
  ∀ i j, i ≠ j → L n ≤ AddSubgroup.closure {x | d.fixed i x ∨ d.fixed j x}

theorem cross (e : d.fixed i x) : Cut B i x 0 := by
  have q := (d.valid i).cut x
  rw [diff,e.1,e.2,sub_self,zsmul_eq_mul,mul_zero] at q
  exact q

theorem quiet (s : d.Split n) : Quiet B L n := by
  intro x m i j p
  have k := s i j p m
  clear m
  induction k using AddSubgroup.closure_induction with
  | mem a h =>
    rcases h with f|f
    · exact ((d.cross f).row _ (B.disjoint _ _ p)).symm.trans (by simp)
    exact ((d.cross f).column _ (B.disjoint _ _ p)).symm.trans (by simp)
  | zero => simp [Frame.entry]
  | add a b _ _ ha hb =>
    unfold Frame.entry at *
    rw [mul_add,add_mul,ha,hb,add_zero]
  | neg a _ ha =>
    unfold Frame.entry at *
    rw [mul_neg,neg_mul,ha,neg_zero]

def closed (L : ℕ → AddSubgroup R) :=
  ∀ {n m : ℕ} {x y : R}, x ∈ L n → y ∈ L m → x*y-y*x ∈ L (n+m)

include d in
theorem graded (c : closed L) : Graded B L where
  bracket := c
  project {n x} h i := by
    have h' := (L n).sub_mem ((L n).add_mem h h)
      ((L n).add_mem (d.plus i n x h) (d.minus i n x h))
    exact ⟨_,(L n).zsmul_mem h' (d.z i),(d.valid i).cut x⟩

def run {A : Finset ℕ} (c : closed L) (m : Mobile B L) (g : Generated B L)
    (s : ∀ i, 0 < i → i ∉ A → d.Split i) (w : ∃ x, Word L n x ∧ x ≠ 0) : Run R I A n :=
  ⟨B,L,m.steps (d.graded c) g,fun i p q => d.quiet (s i p q),w⟩

end Axes

end QIso.Corners
