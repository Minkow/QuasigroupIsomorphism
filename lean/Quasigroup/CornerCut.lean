import Quasigroup.CornerFrame

/-! Only the two end coordinates of a compressed block matter. No
formula is assumed for its new diagonal block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

structure Cut (B : Frame R I) (i : I) (x y : R) : Prop where
  column : ∀ a, a * B.f i = 0 → a * y * B.f i = a * x * B.f i
  row : ∀ b, B.g i * b = 0 → B.g i * y * b = B.g i * x * b
  kill : ∀ a b, a * B.f i = 0 → B.g i * b = 0 → a * y * b = 0

structure Graded (B : Frame R I) (L : ℕ → AddSubgroup R) : Prop where
  bracket : ∀ {n m : ℕ} {x y : R}, x ∈ L n → y ∈ L m → x*y-y*x ∈ L (n+m)
  project : ∀ {n : ℕ} {x : R}, x ∈ L n → ∀ i, ∃ y ∈ L n, Cut B i x y

namespace Graded
variable (h : Graded B L)
include h

theorem isolate (s : x ∈ L n) (d : i ≠ j) :
    ∃ y ∈ L n, y * B.f j = B.f i * B.entry x i j ∧
      ∀ k, k ≠ i → k ≠ j → B.g k * y = 0 := by
  obtain ⟨a,ha,p⟩ := h.project s j
  obtain ⟨y,hy,q⟩ := h.project ha i
  refine ⟨y,hy,?_,?_⟩
  · have z : B.o * (y * B.f j) = 0 := by
      rw [←mul_assoc]
      exact q.kill _ _ (B.of' i) (B.disjoint _ _ d)
    have v (k : I) (e : k ≠ i) : B.g k * (y * B.f j) = 0 := by
      rw [←mul_assoc]
      exact q.kill _ _ (B.disjoint _ _ e) (B.disjoint _ _ d)
    rw [B.one_row _ i z v,←mul_assoc (B.g i),q.row _ (B.disjoint _ _ d),
      p.column _ (B.disjoint _ _ d)]
    rfl
  intro k ki kj
  apply B.no_col
  · exact q.kill _ _ (B.disjoint _ _ ki) (B.og i)
  intro r
  by_cases e : i = r
  · subst r
    rw [q.column _ (B.disjoint _ _ ki)]
    exact p.kill _ _ (B.disjoint _ _ kj) (B.disjoint _ _ d.symm)
  exact q.kill _ _ (B.disjoint _ _ ki) (B.disjoint _ _ e)

omit h in
theorem detection (s : x ∈ L n) (d : i ≠ j)
    (small : ∀ x ∈ L n, ∃ y, Cut B j x y ∧ Cut B i y 0) : B.entry x i j = 0 := by
  obtain ⟨y,p,q⟩ := small _ s
  rw [Frame.entry,←p.column _ (B.disjoint _ _ d),←q.row _ (B.disjoint _ _ d),mul_zero,zero_mul]

end Graded

end QIso.Corners
