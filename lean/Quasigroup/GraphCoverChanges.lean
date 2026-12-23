import Quasigroup.GraphCoverAnalysis

/-! All three lists transport with only source-side validity checks. The domain may contain several characteristics. -/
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
open Palette
variable [Fintype X] [Fintype U] [Fact p.Prime] [Module (ZMod p) U]
    (A : X → Finset U)
variable [Fintype Y] [Fintype V]
  (D : Y → Finset V) (E : X ≃+ Y) (e : U ≃+ V)
  (rel : ∀ x y, y ∈ A x ↔ e y ∈ D (E x)) (z : tight A p T d)

include rel z
omit [Fact p.Prime] [Module (ZMod p) U]

theorem vertical :
    carries e.toEquiv (points A p T d) (points D p T d) := by
  have v := Cluster.qualified E e rel (Palette.all _) (Palette.all _) (2^densityBits d)
  intro y
  exact (Cluster.output_iff E e v z (Palette.all _) (Palette.all _)
    (Palette.all _) (Palette.all _) y).symm

theorem functional :
    Cluster.Paired E (ZMod.ringEquivCongr (Fintype.card_congr E.toEquiv)).toAddEquiv
      (chars A p T d) (chars D p T d) := by
  have v := Cluster.qualified E e rel (Palette.all _) (Palette.all _) (2^densityBits d)
  apply additive_move
  intro L
  exact Cluster.error_iff E e v z (Palette.all _) (Palette.all _)
    (Palette.all _) (Palette.all _) _ _

theorem paired (a : clear A p T d) :
    Cluster.Paired E e (graphs A p T d) (graphs D p T d) := by
  have v := Cluster.qualified E e rel (Palette.all _) (Palette.all _) (2^densityBits d)
  exact Cluster.centers_equiv E e v z (Palette.all _) (Palette.all _)
    (Palette.all _) (Palette.all _) a

end QIso.GraphCover

