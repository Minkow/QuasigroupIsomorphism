import Quasigroup.PlotStorage

/-! Lift bounded child formulas to a bounded parent. All children refer to restrictions of the input, even for hits on correctly predicted cells. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
namespace Formula
variable {w k m W : ℕ} {τ L γ d : ℝ}
  (a : Key (B::s) Z) (f : Cell (B::s) → Z) (P : Plan (B::s))

def Representable (w k m : ℕ) (f : Cell s → Z) :=
  ∃ F : Formula Z s, F.Valid f ∧ F.Budget w k m

theorem base (f : Cell ([] : Shape.{u}) → Z) : Representable w k m f :=
  ⟨.constant (f 0),.constant,trivial⟩

def errors (x : Cell (B::s)) := a.evaluate x ≠ f x

theorem assemble (j : a.k ≤ k) (l : a.m ≤ m)
    (r : P.names.length ≤ w) (v : P.Covers (errors a f))
    (c : ∀ g ∈ P.names, Representable w k m (restrict f g)) :
    Representable w k m f := by
  let g := P.names.get
  choose U u b using (show ∀ i, ∃ F : Formula Z (g i).domain,
      F.Valid (restrict f (g i)) ∧ F.Budget w k m from
    fun i => c (g i) (List.get_mem _ _))
  have e : Near (List.ofFn g) a.evaluate f := by rw [List.ofFn_get]; exact v
  exact ⟨branch a g U,Valid.branch e u,r,j,l,b⟩

theorem layer (j : a.k ≤ k) (t : a.m ≤ m)
    (r : P.Bounded W) (z : (s.length+1)*W ≤ w)
    (s₁ : density (errors a f) ≤ d)
    (l : 1 ≤ L) (q : 0 ≤ γ) (ok : Plan.Ready τ L γ P (errors a f))
    (slack : L^(s.length+1) * (d+((s.length+1:ℕ):ℝ)*γ) < 1)
    (c : ∀ g ∈ P.names, Representable w k m (restrict f g)) :
    Plan.Alert τ L P (errors a f) ∨ Representable w k m f := by
  have h : L^(B::s).length * (density (errors a f)+(B::s).length*γ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add s₁ le_rfl) (pow_nonneg (le_trans zero_le_one l) _)) slack
  rcases P.exhaustive _ r l q ok h with v|⟨b,v,_⟩
  · exact Or.inl v
  exact Or.inr (assemble _ _ _ j t (b.trans z) v c)

end Formula

end QIso.Plot

