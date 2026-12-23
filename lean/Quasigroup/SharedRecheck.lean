import Quasigroup.SharedGroup

/-! Run the early tests and the single-packet numbering on the recoded table. Every failed test is still an exit on the original product. -/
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
    [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
open Forecast
variable (h : Costs T d η) (cap : G.card ≤ 2^prefixBits T) (len : s.length ≤ T)
    (small : Palette.Small t d) (q : Panel.Range W T d η ζ)
    (primes : ∀ i, p i ≤ 2^W) (base : n ≤ 2^T) (sq : Squarefree n)
    (quiet : ¬ Panel.Signal G F id e₀ p d η ζ)

omit [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)] [NeZero n] in
include quiet in
theorem no_vectors :
    ¬ VectorExit (Panel.product s) p (Palette.encode F ∘ F) (Panel.target e₀) G
      (fun y => Palette.encode F ∘ y) d η :=
  fun u => quiet (Panel.overloaded G F id e₀ p
    (decode_exit (Panel.product s) p F (Panel.target e₀) G id u))

include h cap quiet in
theorem no_point :
    ¬ SmallExit (Panel.product s) p c (Palette.encode F ∘ F)
      (enumeration _) (fun _ => enumeration _) (Palette.all _) n T d η :=
  fun u => no_vectors p quiet
    (point_exit (Panel.product s) p h c (Palette.encode F ∘ F) _ _
      (Panel.target e₀) (enumeration _) (fun _ => enumeration _) (Palette.all _)
      (fun _ => Palette.all _) (Palette.all _) (fun _ => Palette.all _)
      G (fun y => Palette.encode F ∘ y) cap u)

include h cap len small q primes quiet in
theorem clear :
    ¬ Interrupt (Panel.product s) p c (Palette.encode F ∘ F)
      (enumeration _) (fun _ => enumeration _) n T W d := by
  intro bad
  have size : Fintype.card (Focus s) ≤ T := by rw [Panel.width]; exact len
  have b := fun i => (primes i).trans (Nat.pow_le_pow_right (by decide) q.width)
  rcases early (Panel.product s) p h c _ _ _ b (Palette.all _)
      (fun _ => Palette.all _) bad with v | u
  · exact no_vectors p quiet (overload (Panel.product s) p h size
      (Panel.from_target e₀ small) c _ (Panel.target e₀) G _
      q.width q.inverse cap v)
  exact no_point (n := n) p c h cap quiet
    (to_small (Panel.product s) p c _ _ _ (Palette.all _) u)

end QIso.Shared

