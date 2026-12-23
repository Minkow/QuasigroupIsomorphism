import Quasigroup.DistanceKeys
import Quasigroup.DistanceSeparate
import Quasigroup.ForecastOutcome

/-! Nearness is a property of a decoded table at a fixed accuracy. A true transport may carry the presentation along, and an independent target presentation pulls back. -/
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

variable [Fintype X]

def Near (F P : X → Z) (n d : ℕ) :=
  Rep n (budget d+1) P ∧ error F P ≤ dyadic (finalBits d)

def FitsKey (F : Cell s → Z) (n d : ℕ) (K : Key s Z) :=
  K.k ≤ budget d + 1 ∧ K.m = n ∧ error F K.evaluate ≤ dyadic (finalBits d)

theorem near (b : FitsKey F n d K) : Near F K.evaluate n d :=
  ⟨normal K b.1 b.2.1,b.2.2⟩

theorem push (e : Move s s') (same : ∀ x, G (e.act x) = F x)
    (b : FitsKey F n d K) : FitsKey G n d (K.push e) :=
  ⟨b.1,b.2.1,(move e.act.toEquiv same (K.transport e)).symm.le.trans b.2.2⟩

theorem carry (e : Move s s') (same : ∀ x, G (e.act x) = F x)
    (b : Accurate F n d) : Accurate G n d := by
  obtain ⟨K,u⟩ := b
  exact ⟨K.push e,push e same u⟩

theorem pull (e : Cell s ≃+ Cell s') (same : ∀ x, G (e x) = F x)
    (b : FitsKey G n d M) : Near F (fun x => M.evaluate (e x)) n d := by
  refine ⟨?_,(move e.toEquiv same (S := M.evaluate) (fun _ => rfl)).le.trans b.2.2⟩
  rw [← b.2.1]
  exact (across M e).small b.1

end QIso.Distance

