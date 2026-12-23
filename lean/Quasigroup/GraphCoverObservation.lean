import Quasigroup.PanelWindow

/-! Apply the rank tests to a relation whose output is an ordinary slot. A failure constrains that same slot, with only temporary names for the source observations. -/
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
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fact p.Prime] [Module (ZMod p) U] [Module (ZMod p) V]
    (A : X → Finset U) (B : J → Y → Finset V)
    (h : Costs T d η) (cap : H.card ≤ 2^prefixBits T)
    (w : W ≤ T) (inv : 1 ≤ η*W)

def accepts (e : U ≃+ V) := ∃ j ∈ H, ∃ E : X ≃+ Y, ∀ x y, y ∈ A x ↔ e y ∈ B j (E x)

include h cap w inv in
omit [Fintype X] [Fintype U] [Fintype V] in
theorem observation (sz : Fintype.card Y ≤ 2^(d*T))
    (bad : Cluster.Overload (unit U) A T W d p) :
    Thinning.Images p d η (accepts H A B) := by
  obtain ⟨q,x,u⟩ := read_high A bad
  let D (j : J × Labels T d q Y) := readout p (B j.1) T d q j.2
  have b : H.card ≤ 2^d :=
    cap.trans (Nat.pow_le_pow_right (by decide) (persistent h.window h.positive))
  have a : 0 < W := by
    by_contra! t
    rw [show W = 0 by omega] at inv
    norm_num at inv
  obtain ⟨one,len,price,free,y,m,t⟩ := offered _ D inv a w (label_pos q)
    (label_price h.valid w q) u (widened H q b sz)
  refine ⟨_,y,_,one,len,(tuple.mp m).2,price,free,?_⟩
  rintro e ⟨j,l,E,s⟩
  exact t (j,rename E x) (mem_product.mpr ⟨l,mem_univ _⟩) e
    (moved p A (B j) E e s q x)

end QIso.GraphCover

