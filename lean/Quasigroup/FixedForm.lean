import Quasigroup.StarForm
import Quasigroup.RankCriterion
import Quasigroup.NormAnswer
import Mathlib.FieldTheory.Finiteness

/-! On a fixed simple factor, the norm equation is isometry between
two concrete sesquilinear forms. The order of the factors in the
twist agrees with the convention used in the lifting recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

open Congruence
variable [StarRing (End K V)]
namespace WithAdjoint
variable (D : WithAdjoint K V)

def twist (h : End K V) (hs : star h = h) (hu : IsUnit h) : Form K V where
  σ := D.form.σ
  ε := D.form.ε
  val x y := D.form x (h y)
  add x y z := by rw [map_add,D.form.add]
  scale a x y := by rw [map_smul,D.form.scale]
  swap x y := by rw [← D.form.swap x (h y),D.balanced,hs]
  reg x eq := by
    apply D.form.reg
    intro y
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨a,rfl⟩ := (Ranks.equiv u).surjective y
    exact eq a

def units (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] :
    (V ≃ₗ[K] V) →* (End K V)ˣ where
  toFun := Ranks.unit
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem coefficient (g : V ≃ₗ[K] V) (x y : V) :
    D.form (g x) (g y) = D.form x (norm (units K V g) y) :=
  D.balanced g.toLinearMap x (g y)

theorem equality (g : V ≃ₗ[K] V) (h : End K V) :
    norm (units K V g) = h ↔ ∀ x y, D.form (g x) (g y) = D.form x (h y) := by
  refine ⟨fun e x y => by rw [D.coefficient,e],?_⟩
  intro t
  ext y
  apply sub_eq_zero.mp
  apply D.form.right_reg
  intro x
  rw [D.form.sub_right,← D.coefficient,t,sub_self]

theorem test (h : End K V) (hs : star h = h) (hu : IsUnit h) (g : V ≃ₗ[K] V) :
    norm (units K V g) = h ↔ (D.twist h hs hu).isometry D.form g :=
  D.equality g h

theorem iso_image :
    D.form.iso.map (units K V) = Layer.exactGroup (End K V) := by
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (D.equality g 1).mpr hg
  intro h
  let f := Ranks.equiv u
  have e : units K V f = u := Units.ext rfl
  exact ⟨f,(D.equality f 1).mp (by rw [e]; exact h),e⟩

end WithAdjoint
end QIso.Sesqui
