import Quasigroup.CatalogList

/-! The complete accounting applies to the original target list, including repeated table values, before the actual candidate formulas are tested for transport. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Palette Numbering.Paper
open Shared (rel allowance)
variable (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
open Forecast
variable (H : Finset J) (g : J → Cell t → Z)

def Compiled (F : Cell s → Z) (T n d r : ℕ) :=
  ∃ (A : Formula Z s) (R : Reader Z s t (Formula Z t)),
    A.Valid F ∧ A.Budget (fan T) (budget d+1) n ∧
    A.evaluate = F ∧ A.nodes ≤ 2^(17*T^6) ∧ A.cost ≤ 2^footprint d ∧
    R.pool.asks.card ≤ A.cost ∧
    Sound (rel (H.image g) F) answer (allowance T s.length) R A.push ∧
    Covers e₀ p R A (H.image g) F r d T ∧
    (∑ j ∈ H, (attempts e₀ p R r d (g j)).count) ≤ 2^prefixBits T

theorem transfer (u : ¬ Panel.Signal H F g e₀ p d η ζ) :
    ¬ Panel.Signal (H.image g) F id e₀ p d η ζ := by
  rintro ⟨i,v⟩
  apply u
  refine ⟨i,v.restrict ?_⟩
  rintro _ ⟨e,⟨j,m,w⟩,rfl⟩
  exact ⟨e,⟨g j,mem_image.mpr ⟨j,m,rfl⟩,w⟩,rfl⟩

theorem total_price {R : Reader Z s t (Formula Z t)} {A : Formula Z s}
    (types : 2 ≤ T) (len : s.length ≤ T) (cap : H.card ≤ 2^(prefixBits T/2))
    (v : Covers e₀ p R A (H.image g) F r d T) :
    (∑ j ∈ H, (attempts e₀ p R r d (g j)).count) ≤ 2^prefixBits T := by
  refine (sum_le_sum (fun j m => (v _ (mem_image_of_mem g m)).1)).trans ?_
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ cap).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := (Shared.sizes types len).2.2
  omega

end QIso.Catalog

