import Quasigroup.GraphCoverComplete
import Quasigroup.PlotFormulaMove

/-! A fixed target shape for each recursive restriction. The deleted slot is determined by the chart, independently of the images of its matrix entries. -/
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

def project : {s t : Shape.{u}} → (e₀ e : Move s t) → (g : Chart s) →
    Move g.domain (e₀.send g).domain
  | _, _, .cons _ _, .cons _ e, .last _ => e
  | _, _, .cons _ a, .cons b e, .old g => .cons b (project a e g)

def rebase (h : t = t') (e : Move s t) : Move s t' := h ▸ e

theorem rebase_cons (h : t = t') (e : Move s t) (b : B.V ≃+ C.V) :
    rebase (congrArg (List.cons C) h) (.cons b e) = Move.cons b (rebase h e) := by
  cases h
  rfl

theorem fixed (e₀ e : Move s t) (g : Chart s) :
    ∃ h : (e.send g).domain = (e₀.send g).domain,
      rebase h (e.descend g) = project e₀ e g := by
  induction e₀ with
  | nil => cases g
  | @cons B C s t b a ih =>
    cases e with
    | cons c e =>
      cases g with
      | last L => exact ⟨rfl,rfl⟩
      | old g =>
        obtain ⟨h,v⟩ := ih e g
        exact ⟨congrArg (List.cons C) h,
          (rebase_cons h (e.descend g) c).trans (congrArg (Move.cons c) v)⟩

def retype (h : t = t') (f : Cell t → Z) : Cell t' → Z := h ▸ f

theorem compatible (h : t = t') (f : Cell t → Z) (e : Move s t) (x : Cell s) :
    retype h f ((rebase h e).act x) = f (e.act x) := by
  cases h
  rfl

theorem restriction (e₀ e : Move s t) (g : Chart s) {f : Cell s → Z} {m : Cell t → Z}
    (same : ∀ x, m (e.act x) = f x) :
    ∃ h : (e.send g).domain = (e₀.send g).domain,
      ∀ x, retype h (Plot.restrict m (e.send g)) ((project e₀ e g).act x) =
        Plot.restrict f g x := by
  obtain ⟨h,v⟩ := fixed e₀ e g
  refine ⟨h,fun x => ?_⟩
  rw [← v,compatible]
  simp only [Plot.restrict,Function.comp_apply,e.write,same]

end QIso.Restriction

