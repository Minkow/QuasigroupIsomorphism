import Quasigroup.PanelWindow

/-! A violation on one fiber produces a genuine exit for that slot, uniformly over the given family of possible target fibers. -/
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

open Palette Concentration
variable [Fintype X] [Fintype Y]
    [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (S : Finset X) (D : J → Finset Y)
    (ρ : Panel.Room d) (q : Panel.Range W T d η ζ)

include ρ q

theorem fibre (len : 1 ≤ l) (low : l ≤ limitArity d) (size : H.card ≤ 2^(d*l))
    (small : Fintype.card X ≤ 2^d) (other : Fintype.card Y ≤ 2^d)
    (large : (2:ℝ)^(20*η*d) ≤ Fintype.card X) (prime : p ≤ 2^W)
    (bad : Bad (Palette.cutoff W l) S) :
    Exit p d η ζ (Thinning.Related H S D) := by
  have h := q.costs ρ
  have w : 0 < W := lt_of_lt_of_le (by decide) (ρ.bound W q.height)
  have k := q.width.trans h.auxiliary
  obtain ⟨a,b,g⟩ := q.rational
  let r := Thinning.reduce S H D (enumeration _) (enumeration _) (Palette.all _)
    (Palette.all _) q.inverse w len size other (enumeration _) (Palette.all _)
    low ρ.thin k prime g q.top large bad
  have e : Extent X p W d := ⟨h.positive,w,prime,q.height,small⟩
  have t : Extent Y p W d := ⟨h.positive,w,prime,q.height,other⟩
  exact Middle.from_reduction _ e t q.price _ _ _ (Palette.all _) len q.inverse ρ.middle k r

end QIso.GraphCover

