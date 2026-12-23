import Quasigroup.SharedFamily

/-! The actual nonzero entries of a source key come from the integer score pool. The zero coordinates used as padding require no labels. -/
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

def Ratings (n : ℕ) [NeZero n] (M : AddSubgroup (Form (Cell s))) (c : Palette.Code F d) :=
  rated n M c (Palette.encode F ∘ F) (threshold d)

include p h b in
theorem fixed_entry (u : Clean (Ratings n M c) (slots M))
    {y : Cell t → Z} (m : rel G F y e) (m' : rel G F y e') (v : Same G F e₀ k e e')
    (w : Option (Ratings n M c)) :
    (entry _ w).1 ∘ e.act.symm = (entry _ w).1 ∘ e'.act.symm := by
  cases w with
  | none => rfl
  | some w =>
    have align (E : Move s t) (m : rel G F y E) (x : Cell s) :
        (Palette.encode F ∘ y) (E.act x) = (Palette.encode F ∘ F) x :=
      congrArg (Palette.encode F) (m.2 x)
    have l : w.val.2 ∈ M := w.property.1.1
    exact unique u (h y e m) (align e m) (h y e' m') (align e' m') w.property
      (polar p v _ (moves h b l))

include p h b in
theorem fixed_key {Γ : Set (Predictor.Pair n (Cell s))} (eq : Γ = Ratings n M c)
    (valid' : Γ ⊆ valid n M) (u : Clean Γ (slots M)) (B : Fin r → Option Γ)
    (L : (Fin r → ZMod n) → Alphabet F) :
    Fixed G F e₀ k (restoreKey F (Key.build valid' B L)) := by
  intro y e e' m m' v
  subst Γ
  exact restored (Key.build valid' B L) (decode F) (fun i =>
    fixed_entry p c h b u m m' v (B i))

end QIso.Shared

