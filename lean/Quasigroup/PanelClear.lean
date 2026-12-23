import Quasigroup.PanelPacket
import Quasigroup.PanelNumber

/-! Eliminate the indexing premise for a single table. Project the image of the packet back to the true component maps before extracting the independent tuple. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
  (h : Costs T d η) (r : Thinning.Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (price : 1 ≤ ζ*W)
  (q : Thinning.Ratio η d a b) (up : η ≤ 1)
  (lg : d+2 ≤ 2^W) (ok : Middle.Window d)
variable (primes : ∀ i, p i ≤ 2^W)
  (large : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V)
variable {n : ℕ} [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
  (modulus : n ≤ 2^T) (sq : Squarefree n)
open Numbering.Paper
variable {c : Code f d} (v : Ready (product s) p f n T d c)

include v in
theorem project (i : Focus s) :
    ∀ b, Thinning.dualRelated (p i) (action H f g e₀ i) b →
      projected p (packet f p n T d c) H (other f g e₀ p n T d c) i b := by
  rintro _ ⟨_,⟨e,⟨j,y,t⟩,rfl⟩,rfl⟩
  exact ⟨j,y,components e₀ e,paired f g e₀ p v j e t,rfl⟩

include h cap len small k primes v in
theorem cleared :
    Signal H f g e₀ p d η ζ ∨
    Indexed (product s) p (centers (product s) p f n T d c) (lengthCap η) d := by
  have b : ∀ i, p i ≤ 2^T := fun i => (primes i).trans (Nat.pow_le_pow_right (by decide) k)
  have y := number p (packet f p n T d c) H (other f g e₀ p n T d c) h.fits cap
    (affordable f p len v h.fits.types) b (fun j => axis_size _ small)
  rcases y with ⟨i,u⟩ | ⟨m,B,ok⟩
  · exact Or.inl ⟨i,Or.inl (Or.inr (Thinning.restrict u (project H f g e₀ p v i)))⟩
  exact Or.inr (indexed_batch (U := @src s) p id (product s) _ ok (by
    exact Finset.Subset.refl _))

include h r cap len small k w inv price q up lg ok primes large modulus sq in
theorem prediction : Signal H f g e₀ p d η ζ ∨ Accurate f n d := by
  rcases one_table H f g e₀ p h r cap len small k w inv price q up lg ok primes large
    modulus sq with u | ⟨c,v,a⟩
  · exact Or.inl u
  exact (cleared H f g e₀ p h cap len small k primes v).imp_right a

end QIso.Panel

