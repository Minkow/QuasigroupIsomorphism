import Quasigroup.GraphCoverObservation
import Quasigroup.GraphCoverFibre
import Quasigroup.GraphCoverParameters
import Quasigroup.GraphCoverTrim

/-! The fibers are either short or occupy a fixed fraction of the last slot. This requires the absence of a cheap exit only on the actual accepted maps. -/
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

open Concentration
variable {R : U ≃+ V → Prop}

omit [Fintype X] in
theorem alternatives (ρ : Panel.Room d) (q : Panel.Range W T d η ζ)
    (size : Fintype.card Y ≤ 2^(d*T)) (small : Fintype.card U ≤ 2^d)
    (other : Fintype.card V ≤ 2^d)
    (large : (2:ℝ)^(20*η*d) ≤ Fintype.card U) (prime : p ≤ 2^W)
    (matched : ∀ b, R b → accepts H A B b) (quiet : ¬Exit p d η ζ R)
    (old : H.card ≤ 2^prefixBits T) :
    Sparse.Dichotomy A (cut W T) := by
  have h := q.costs ρ
  have short : H.card ≤ 2^d :=
    old.trans (Nat.pow_le_pow_right (by decide) (persistent h.window h.positive))
  let J' := H ×ˢ (univ : Finset Y)
  let D := fun j : J × Y => B j.1 j.2
  have b : J'.card ≤ 2^(d*(T+1)) := by
    rw [card_product,card_univ,Nat.mul_succ,add_comm,pow_add]
    exact Nat.mul_le_mul short size
  intro x
  by_cases z : Palette.Bad (cut W T) (A x)
  · exfalso
    apply quiet
    apply (fibre J' (A x) D ρ q (by omega) (names h) b small other large prime z).restrict
    intro e v
    obtain ⟨j,m,E,y⟩ := matched e v
    exact ⟨(j,E x),mem_product.mpr ⟨m,mem_univ _⟩,fun u => (y x u).symm⟩
  unfold Palette.Bad at z
  by_cases t : (A x).card ≤ cut W T
  · exact Or.inl (Nat.cast_le.mpr t)
  have j := le_of_not_gt (fun c => z ⟨lt_of_not_ge t,c⟩)
  right
  rw [mul_comm,num]
  exact_mod_cast j

end QIso.GraphCover

