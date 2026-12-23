import Quasigroup.CatalogKey

/-! Retain a finite decoder when extracting a successful source prediction. The answers required of the target are bounded by the actual source group of forms. -/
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
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Palette Predictor Score Forecast
open Shared (Moves Ratings rel)
variable [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
   {M : AddSubgroup (Form (Cell s))} (N : (Cell t → Z) → AddSubgroup (Form (Cell t)))
   (c : Palette.Code F d) (h : Moves G F M N) (b : Fintype.card M ≤ 2^k)
open Numbering.Paper

def Selected (G : Finset (Cell t → Z)) (F : Cell s → Z) (k n d : ℕ) :=
  ∃ K : Key s Z, Distance.FitsKey F n d K ∧ Reads G F k K.k K.push

include h b in
theorem select (config : Config T d η) (num : Fintype.card M ≤ 2^budget d)
    (x : List (Cell s)) (v : ∀ i, i ∈ x) (l : List (Alphabet F))
    (u : criteria n M (threshold d) x v l c (Palette.encode F ∘ F) (dyadic (single d))) :
    Plot.obstruction n M (threshold d) x v c (Palette.encode F ∘ F) ∨
      Selected G F k n d := by
  rcases u with a | ⟨z,y,m⟩
  · exact Or.inl (Or.inl a)
  rcases m with a | ⟨clean,B,_,error⟩
  · exact Or.inl (Or.inr ⟨z,y,a⟩)
  let sub := sub_valid (indicators c (Palette.encode F ∘ F)) (start x z v) (threshold d)
  let L := Predictor.read (values B) c (Palette.encode F ∘ F) l
  let K := Key.build sub B L
  have r := key N c h b z (Shared.labels (start x z v)) sub clean B L
  refine Or.inr ⟨restoreKey F K,⟨key_count M num,rfl,?_⟩,r⟩
  rw [Distance.error,same_errors]
  exact error.trans (final_error config.window (by rw [Fintype.card_fin]; exact bit_room config))

end QIso.Catalog

