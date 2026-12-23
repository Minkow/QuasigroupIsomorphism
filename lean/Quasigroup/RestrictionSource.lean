import Quasigroup.RestrictionSlots

/-! Passing from arbitrary target indices to distinct target tables. The set of all compatible moves is unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}
variable {G : Finset (Cell t → Z)} {F : Cell s → Z} {e₀ : Move s t}

def fan (T : ℕ) := T*capacity T

theorem start (H : Finset J) (g : J → Cell t → Z) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (v : ¬ Panel.Signal H F g e₀ p d η ζ) :
    Regular (H.image g) F e₀ n W d η ζ := by
  intro i
  letI : Module (ZMod (p i)) (Panel.slot e₀ id i).src.V :=
    inferInstanceAs (Module (ZMod (p i)) i.axis.V)
  letI : Module (ZMod (p i)) (Panel.slot e₀ id i).dst.V :=
    inferInstanceAs (Module (ZMod (p i)) (i.send e₀).axis.V)
  refine ⟨p i,inferInstance,inferInstanceAs (Module (ZMod (p i)) i.axis.V),
    inferInstanceAs (Module (ZMod (p i)) (i.send e₀).axis.V),
    primes i,divides i,sizes i,fun a => v ⟨i,a.restrict ?_⟩⟩
  rintro _ ⟨e,⟨j,m,b⟩,rfl⟩
  exact ⟨e,⟨g j,mem_image.mpr ⟨j,m,rfl⟩,b⟩,rfl⟩

theorem available (u : Regular G F e₀ n W d η ζ) :
    ∃ p : Focus s → ℕ, ∃ _ : ∀ i, Fact (Nat.Prime (p i)),
      ∃ _ : ∀ i, Module (ZMod (p i)) i.axis.V,
      ∃ _ : ∀ i, Module (ZMod (p i)) (i.send e₀).axis.V,
      (∀ i, p i ≤ 2^W) ∧ (∀ i, p i ∣ n) ∧
      (∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
        Fintype.card i.axis.V ≤ 2^d) ∧ ¬ Panel.Signal G F id e₀ p d η ζ := by
  unfold Regular Panel.Every Supported at u
  choose p h A B y using u
  refine ⟨p,h,A,B,fun i => (y i).1,fun i => (y i).2.1,fun i => (y i).2.2.1,?_⟩
  rintro ⟨i,v⟩
  exact (y i).2.2.2 v

end QIso.Restriction

