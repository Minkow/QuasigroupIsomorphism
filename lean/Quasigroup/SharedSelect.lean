import Quasigroup.SharedLifts

/-! Retain the provenance of each phase register when extracting the near prediction from the score criterion. -/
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
variable {d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Fourier Predictor Score
variable {M : AddSubgroup (Form (Cell s))} {N : (Cell t → Z) → AddSubgroup (Form (Cell t))}
    {e e' : Move s t}
variable [NeZero n] (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (c : Palette.Code F d)
    (h : Moves G F M N) (b : Fintype.card M ≤ 2^k)
open Forecast

def Selected (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t) (k n d : ℕ) :=
  ∃ K : Key s Z, Distance.FitsKey F n d K ∧ Fixed G F e₀ k K

variable [Module (ZMod n) (Cell s)]
include h b p in
theorem select (config : Config T d η) (num : Fintype.card M ≤ 2^budget d)
    (x : List (Cell s)) (v : ∀ i, i ∈ x) (l : List (Alphabet F))
    (u : criteria n M (threshold d) x v l c (Palette.encode F ∘ F) (dyadic (single d))) :
    Plot.obstruction n M (threshold d) x v c (Palette.encode F ∘ F) ∨
      Selected G F e₀ k n d := by
  rcases u with a | ⟨z,y,m⟩
  · exact Or.inl (Or.inl a)
  rcases m with a | ⟨clean,B,_,error⟩
  · exact Or.inl (Or.inr ⟨z,y,a⟩)
  let sub := sub_valid (indicators c (Palette.encode F ∘ F)) (start x z v) (threshold d)
  let L := Predictor.read (values B) c (Palette.encode F ∘ F) l
  let K := Key.build sub B L
  have r := fixed_key (e₀ := e₀) p c h b (labels (start x z v)) sub clean B L
  refine Or.inr ⟨restoreKey F K,⟨key_count M num,rfl,?_⟩,r⟩
  rw [Distance.error,same_errors]
  exact error.trans (final_error config.window (by rw [Fintype.card_fin]; exact bit_room config))

end QIso.Shared

