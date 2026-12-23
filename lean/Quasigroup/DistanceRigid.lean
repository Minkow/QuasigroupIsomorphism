import Quasigroup.DistanceGap
import Quasigroup.DistanceNear

/-! Uniqueness belongs to the predicted colors and therefore to their error set. Neither the phase list nor its scalar dictionary needs to be unique. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {Z : Type w} {l r d T : ℕ} {P Q : X → Z}
open Fourier Fourier.Predictor Plot
variable {s s' : Shape.{u}} {A : Type t} [AddCommGroup A]
open Forecast
variable {F : Cell s → Z} {G : Cell s' → Z} {K L : Key s Z} {M : Key s' Z}
variable (en : Enough T d) (pos : 1 ≤ T) (base : n ≤ 2^T) (sq : Squarefree n)
  (kills : ∀ x : Cell s, n • x = 0)

include en pos base sq kills

theorem rigid {P Q : Cell s → Z} (u : Near F P n d) (v : Near F Q n d) : P = Q :=
  equal sq kills u.1 v.1 u.2 v.2 (gap pos en base)

theorem unique (h : Accurate F n d) : ∃! P, Near F P n d := by
  obtain ⟨K,b⟩ := h
  exact ⟨K.evaluate,near b,fun _ u => rigid en pos base sq kills u (near b)⟩

theorem match_key (e : Cell s ≃+ Cell s') (same : ∀ x, G (e x) = F x)
    (u : FitsKey F n d K) (v : FitsKey G n d M) (x : Cell s) :
    M.evaluate (e x) = K.evaluate x :=
  congrFun (rigid en pos base sq kills (pull e same v) (near u)) x

theorem errors (e : Cell s ≃+ Cell s') (same : ∀ x, G (e x) = F x)
    (u : FitsKey F n d K) (v : FitsKey G n d M) (x : Cell s) :
    M.evaluate (e x) ≠ G (e x) ↔ K.evaluate x ≠ F x := by
  rw [match_key en pos base sq kills e same u v x,same]

end QIso.Distance

