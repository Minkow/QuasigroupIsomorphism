import Quasigroup.SharedData

/-! The two child transports share a target table, a code and therefore the whole transported branch. Other children may have different targets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Restriction Forecast
variable {U V : Block.{a}} {e e' : Move s t}

def Consistent (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t)
    (T : ℕ) (A : Formula Z s) :=
  ∀ y e e', rel G F y e → rel G F y e' →
    Same G F e₀ (allowance T s.length) e e' → A.push e = A.push e'

theorem together {g : Chart s} {A : Formula Z g.domain}
    (N : (Cell t → Z) → List (Chart t))
    (size : ∀ y, (N y).length ≤ fan T)
    (cov : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) → e.send g ∈ N y)
    (z : Consistent (menu G N e₀ g) (Plot.restrict F g) (project e₀ e₀ g) T A)
    {y : Cell t → Z} (m : rel G F y e) (m' : rel G F y e')
    (w : Same G F e₀ (allowance T s.length) e e') : datum g A e = datum g A e' := by
  have i := graph w g (options G F N g size cov)
  obtain ⟨u,b,c⟩ := common G F e₀ N g cov m m' i
  exact equal i (z u _ _ b c (Shared.next G F e₀ N g size cov w))

def Tree (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t) (T n d : ℕ) :=
  ∃ A : Formula Z s, A.Valid F ∧ A.Budget (fan T) (budget d+1) n ∧ Consistent G F e₀ T A

theorem leaf {t : Shape.{a}} (G : Finset (Cell t → Z)) (F : Cell [] → Z)
    (e₀ : Move [] t) : Tree G F e₀ T n d := by
  refine ⟨.constant (F 0),.constant,trivial,?_⟩
  intro y e e' _ _ _
  cases e
  cases e'
  rfl

end QIso.Shared

