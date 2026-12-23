import Quasigroup.PanelWindow
import Quasigroup.PlotSparse

/-! Clipping a large fiber is an equivariant operation. It uses the actual size of each fiber, including on a spurious target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
    {U : Type i} [AddCommGroup U] {V : Type j} [AddCommGroup V]
    {J : Type w} (H : Finset J)

variable (A : X → Finset U) (B : Y → Finset V)
  (E : X ≃+ Y) (F : U ≃+ V)
  (e : ∀ x y, y ∈ A x ↔ F y ∈ B (E x))

include e in
theorem trim (L : ℝ) (x : X) (y : U) :
    y ∈ Sparse.trimmed A L x ↔ F y ∈ Sparse.trimmed B L (E x) := by
  have v : carries F.toEquiv (A x) (B (E x)) := fun z => (e x z).symm
  rw [Sparse.trimmed,Sparse.trimmed,Sparse.large,Sparse.large,v.size]
  split
  · simp
  exact e x y

omit [AddCommGroup X] [AddCommGroup U] in
theorem thin (W L : ℕ) (u : L ≤ 2^W) (x : X) :
    (Sparse.trimmed A (L:ℝ) x).card ≤ 2^W := by
  have t : num (Sparse.trimmed A (L:ℝ) x) ≤ (L:ℝ) :=
    Sparse.trimmed_thin A L (Nat.cast_nonneg _) x
  exact (Nat.cast_le.mp t).trans u

end QIso.GraphCover

