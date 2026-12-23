import Quasigroup.DistanceRepresent
import Quasigroup.PlotKeys

/-! The exact cyclic defect identity recorded with every key implies additive degree at most two, including in characteristic two. -/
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

theorem quadratic (q : X → ZMod n)
    (h : ∀ x y z, defect q (x+y) z = defect q x z + defect q y z) :
    Degree 2 q := by
  intro z t x y
  have e (a : X) : fwdDiff t (fwdDiff z q) a = defect q t z := by
    calc
      _ = defect q (a+t) z - defect q a z := by
        simp only [defect,fwdDiff]
        abel
      _ = _ := by rw [h,add_sub_cancel_left]
  exact (e _).trans (e _).symm

theorem represents (K : Key s Z) : Rep K.m K.k K.evaluate :=
  Rep.of_lookup K.q (fun i => quadratic _ (K.linear i)) K.lookup

theorem across (K : Key s' Z) (E : Cell s ≃+ Cell s') :
    Rep K.m K.k (fun x => K.evaluate (E x)) := by
  simpa using (represents K).affine E.toAddMonoidHom 0

theorem normal (K : Key s Z) (b : K.k ≤ k) (u : K.m = n) :
    Rep n k K.evaluate := u ▸ (represents K).small b

end QIso.Distance

