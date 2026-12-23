import Quasigroup.ForecastEntropyScale

/-! For one output slot the only tests before numbering are an observable rank overload and the two computed graph defects. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Cluster Energy
variable {A : Type s} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {Y : Type w} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y]
  (R : A → Finset Y) (xs : List A) (ys : List Y) {W : ℕ}

def slopes (R : A → Finset Y) (xs : List A) (d : ℕ) :=
  Interpolate.slopes (2^densityBits d) xs R

def selected (T d : ℕ) :=
  centers (slopes R xs d) (p^radius d) xs ys (centerBound p T d)

def vertical (T d : ℕ) :=
  outputs (slopes R xs d) (p^radius d) xs ys (centerBound p T d)

def horizontal (T d : ℕ) :=
  errors (slopes R xs d) (p^radius d) xs ys (centerBound p T d)

def unit (Y : Type w) [AddCommGroup Y] (_ : Unit) := AddMonoidHom.id Y

def Defect (T d : ℕ) :=
  Tight (slopes R xs d) p (width T) (p^radius d) ∧
  (vertical p R xs ys T d).card ≤ badCap p T d ∧
  (horizontal p R xs ys T d).card ≤ badCap p T d ∧
  ((∃ y ∈ vertical p R xs ys T d, y ≠ 0) ∨ (∃ φ ∈ horizontal p R xs ys T d, φ ≠ 0))

def Stop (T W d : ℕ) := Overload (unit Y) R T W d p ∨ Defect p R xs ys T d

variable {S : Scale (A × Y)}
theorem check (h : Config T d η) (w : W ≤ T) (prime : p ≤ 2^T)
    (fiber : ∀ x, (R x).card ≤ 2^densityBits d)
    (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
    (sq : Squarefree S.m) (sz : S.n ≤ 4*(d:ℝ)^2) (ex : S.L ≤ T) :
    Stop p R xs ys T W d ∨
      ((selected p R xs ys T d).card < p^width T ∧
      Clear (slopes R xs d) (p^radius d) xs ys (centerBound p T d) ∧
      Sparse.Conditions (K := ZMod p) (I := Fin (side d))
        S R (selected p R xs ys T d) (tau d η) (rho d)) := by
  have j : Fintype.card Unit ≤ T := by
    rw [Fintype.card_unit]; have v := h.window.types; omega
  have s : separates (unit Y) := fun _ _ e => congrFun e ()
  rcases inspect (unit Y) h.valid w j prime fiber fx s with o|⟨t,c⟩
  · exact Or.inl (Or.inl o)
  have z := residual t fx fy (Forecast.margins h prime sq sz ex) c fiber
  obtain ⟨b,u,v,j⟩ := z
  rcases j with g|g|⟨l,k,_⟩
  · exact Or.inl (Or.inr ⟨t,u,v,Or.inl g⟩)
  · exact Or.inl (Or.inr ⟨t,u,v,Or.inr g⟩)
  exact Or.inr ⟨b,l,k⟩

end QIso.Forecast

