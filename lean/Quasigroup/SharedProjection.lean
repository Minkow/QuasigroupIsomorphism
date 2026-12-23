import Quasigroup.SharedShape

/-! A common record survives restriction to any graph. The cost in single-matrix lists is just the logarithm of the number of child targets of one fixed parent target. -/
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
variable {l : ℕ} {a : Ω → Move s t} {e t₁ : Ω}
open Restriction

theorem Coherent.project (v : Coherent D k e₀ a e t₁) (g : Chart s) :
    Coherent D k (Restriction.project e₀ e₀ g) (fun i => Restriction.project e₀ (a i) g) e t₁ := by
  have w := projection (fun M => ∃ i, M = Panel.slot e₀ a i) e₀ a (fun i => ⟨i,rfl⟩) g
  intro i j
  obtain ⟨x,h⟩ := w i
  obtain ⟨y,q⟩ := w j
  rw [h,q]
  exact v x y

theorem Coherent.weaken (v : Coherent D k e₀ a e t₁) (h : l ≤ k) :
    Coherent D l e₀ a e t₁ := by
  intro i j
  exact ⟨fun B y => (v i j).1 B (y.weaken h),fun p c B y =>
    (v i j).2 p c B (y.weaken h)⟩

theorem lower {L : Type i} {E : L → Move s t → Prop}
    (u : J → Finset L) (b : ∀ j, (u j).card ≤ 2^r)
    (p : ∀ j x, D j x → active E (u j) (a x))
    (v : Coherent D (r+k) e₀ a e t₁) : Coherent E k e₀ id (a e) (a t₁) := by
  intro i j
  constructor
  · intro B y
    exact (v i j).1 B (Narrow.lower (a := a) (E := E) u b p y)
  intro q h B y
  exact (v i j).2 q h B (Narrow.lower (a := a) (E := E) u b p y)

def per (T : ℕ) := 17*T^5
def allowance (T r : ℕ) := per T*(r+1)

theorem down (g : Chart s) :
    allowance T s.length = per T + allowance T g.domain.length := by
  rw [← g.lower,allowance,allowance,mul_add _ _ 1,mul_one,add_comm]

end QIso.Shared

