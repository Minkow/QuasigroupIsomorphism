import Quasigroup.CatalogSelect

/-! Apply the decoder construction to the actual family of spectral centers after both early and late failures have been ruled out. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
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
    [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
open Forecast
variable (h : Costs T d η) (cap : G.card ≤ 2^prefixBits T) (len : s.length ≤ T)
    (small : Palette.Small t d) (q : Panel.Range W T d η ζ)
    (primes : ∀ i, p i ≤ 2^W) (base : n ≤ 2^T) (sq : Squarefree n)
    (quiet : ¬ Panel.Signal G F id e₀ p d η ζ)
open Shared (clear no_point covariant quota)

include h cap len small q primes base sq quiet
theorem predict (ok : Passed W 1 (panel F (sideLen d))) (w : 0 < W) :
    Selected G F (Shared.allowance T s.length) n d := by
  obtain ⟨c⟩ := binary (color_order h.window w q.width len ok)
  let a := Panel.product s
  let f := Palette.encode F ∘ F
  let l := enumeration (Cell s)
  let v := fun i : Focus s => enumeration (i.axis.V →+ ZMod (p i))
  have size : Fintype.card (Focus s) ≤ T := by rw [Panel.width]; exact len
  have b := fun i => (primes i).trans (Nat.pow_le_pow_right (by decide) q.width)
  have r := Panel.from_target e₀ small
  have z : Fintype.card (Fin (sideLen d^3)) ≤ 2^budget d := by
    rw [Fintype.card_fin]
    exact bit_room h.toConfig
  have y := (after_recode F (Palette.encode F) (sideLen d)).trans (panel_bound w len ok)
  have no := clear (n := n) p c h cap len small q primes quiet
  have hi : Ready a p F n T d c :=
    ⟨certificate a p h.toConfig base size r c f l v b q.width (Palette.all _)
       (fun _ => Palette.all _) sq z no,
     count_centers a p h.toConfig base size r c f l v b q.width (Palette.all _)
       (fun _ => Palette.all _) sq z no⟩
  have idx := (Panel.cleared G F id e₀ p h cap len small q.width primes hi).resolve_left quiet
  have stop := no_point (n := n) p c h cap quiet
  rcases Forecast.predict a p h.toConfig base size r c f l v b q.width (Palette.all _)
      (fun _ => Palette.all _) sq z y (enumeration _) (Palette.all _) no idx with u|x
  · exact (stop (off a p h base size r c f l v b q.width (Palette.all _)
      (fun _ => Palette.all _) sq z no u)).elim
  have mv := covariant (G := G) (e₀ := e₀) p c hi
  have u := select _ c mv (quota p c h.fits len b idx) h.toConfig
    (from_index a p h.toConfig size b idx).1 l (Palette.all _) (enumeration _) x
  exact u.resolve_left (fun bad => stop (late a p h base size c f l v b (Palette.all _)
    z idx hi.1 bad))

end QIso.Catalog

