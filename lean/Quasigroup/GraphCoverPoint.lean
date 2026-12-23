import Quasigroup.PanelWindow

/-! Any small equivariant list with a nonzero member gives an independent primal one-tuple. The assertion applies without change when the underlying action is already dual. -/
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

variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (S : Finset X) (D : J → Finset Y)
    (h : Costs T d η) (bound : H.card ≤ 2^prefixBits T)

include h bound

theorem point (s : Tiny S d η) :
    Thinning.Images p d η (Thinning.Related H S D) := by
  obtain ⟨price,nz,x,_,v,t⟩ := replay S H D h bound s
  let L := candidates S.card H D
  have short : ((1:ℕ):ℝ) ≤ η*d :=
    (Nat.cast_le.mpr h.fits.positive).trans (small_length h.fits)
  refine ⟨1,fun _ => x,L.image (fun y _ => y),le_rfl,short,solitary v,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (price.le.trans ?_)
    unfold unitCost
    push_cast at short ⊢
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · intro y b
    obtain ⟨z,a,rfl⟩ := mem_image.mp b
    exact solitary (by rintro rfl; exact nz a)
  rintro e ⟨j,m,u⟩
  exact mem_image.mpr ⟨_,t j m e u,rfl⟩

end QIso.GraphCover

