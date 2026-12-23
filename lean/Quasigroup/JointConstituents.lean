import Quasigroup.JointObstruction

/-! A single additive copy of a natural module suffices. No chosen tensor coordinates, field identification, or decomposition of the whole restriction is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

variable {U : Type v} [AddCommGroup U] (ρ : R →* AddAut U)
  {K : Type v} [Field K] [Module K U]

def LinearCopy (ρ : R →* AddAut U) : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Module K U),
    (∀ g (a : K) u, ρ g (a • u) = a • ρ g u) ∧
    ∀ f : Module.End K U, LinearMap.det f = 1 → ∃ g, ∀ u, f u = ρ g u

def isometry (B : Sesqui.Form K U) (q : U → K) (f : U ≃ₗ[K] U) :=
  (∀ x y, B (f x) (f y) = B x y) ∧ ∀ x, q (f x) = q x

def FormCopy (ρ : R →* AddAut U) : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Module K U) (_ : Finite K)
    (B : Sesqui.Form K U) (q : U → K),
    (∀ g (a : K) u, ρ g (a • u) = a • ρ g u) ∧
    (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧ (∀ g x, q (ρ g x) = q x) ∧
    (q = 0 ∨ (∀ (a : K) x, q (a•x) = a*a*q x) ∧
       ∀ x y, q (x+y) = q x+q y+B x y) ∧
    ∀ f g, isometry B q f → isometry B q g → ∃ a, ∀ x, ρ a x = ⁅f,g⁆ x

def AltCopy [Module (ZMod p) U] (ρ : R →* AddAut U) :=
  letI := DistribMulAction.compHom U ρ
  ∃ (I : Type v) (_ : Fintype I) (_ : Nonempty I)
    (F : Deleted.Space p I →ₗ[ZMod p] U),
    Deleted.Model (⊤ : Subgroup R) F ∧ Deleted.Rich (⊤ : Subgroup R) F

def Constituent (R : Subgroup Q.Marginal) : Prop :=
  ∃ (U : Type v) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Nontrivial U)
    (ρ : R →* AddAut U) (ι : U →+ Q.X), Function.Injective ι ∧
    (∀ g x, ι (ρ g x) = action R g (ι x)) ∧
    (LinearCopy ρ ∨ FormCopy ρ ∨ AltCopy ρ)

include irr in
theorem entire [Nontrivial U] (ι : U →+ Q.X) (mono : Function.Injective ι)
    (t : ∀ g x, ι (ρ g x) = action R g (ι x)) :
    ∃ e : Q.X ≃+ U, ∀ g x, e (action R g x) = ρ g (e x) := by
  obtain ⟨y,h⟩ := exists_ne (0:U)
  have n : ι y ≠ 0 := fun z => h (mono (z.trans (map_zero ι).symm))
  have st (a : Q.preimage R) (z : Q.X) (m : z ∈ ι.range) : a • z ∈ ι.range := by
    obtain ⟨u,rfl⟩ := m
    exact ⟨_,t ⟨Q.singleMap a.val,a.property⟩ u⟩
  have onto : Function.Surjective ι := from_simple irr _ n ι.range st ⟨_,rfl⟩
  let d := AddEquiv.ofBijective ι ⟨mono,onto⟩
  refine ⟨d.symm,fun g x => d.injective ?_⟩
  change d (d.symm (action R g x)) = d (ρ g (d.symm x))
  rw [d.apply_symm_apply,show d (ρ g (d.symm x)) = action R g (d (d.symm x)) from t g _,
    d.apply_symm_apply]

end NaturalAction

end QIso.Tensor.Problem
