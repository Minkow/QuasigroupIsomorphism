import Quasigroup.HyperbolicModels

/-! Concrete identifications for the split symplectic, special unitary and orthogonal derived groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def Sp (K : Type u) [Field K] (I : Type v) [Fintype I] :=
  full (alternatingShape K) I

def OmegaPlus (K : Type u) [Field K] (I : Type v) [Fintype I] :=
  ⁅full (quadraticShape K) I,full (quadraticShape K) I⁆

def SU (I : Type v) [Fintype I] (σ : K ≃+* K) (e : Function.Involutive σ) :=
  special (hermitianShape σ e) I

theorem unitary_iff {σ : K ≃+* K} (e : Function.Involutive σ) (t : ∃ x, σ x ≠ x) :
    g ∈ SU I σ e ↔
      (∀ x y, (g x).1 ⬝ᵥ (σ ∘ (g y).2) + (g x).2 ⬝ᵥ (σ ∘ (g y).1) =
        x.1 ⬝ᵥ (σ ∘ y.2) + x.2 ⬝ᵥ (σ ∘ y.1)) ∧ LinearEquiv.det g = 1 := by
  have a (x y : V I K) :
      (hermitianShape σ e).form x y = x.1 ⬝ᵥ (σ ∘ y.2) + x.2 ⬝ᵥ (σ ∘ y.1) := by
    change _ - -1 * _ = _
    rw [neg_one_mul,sub_neg_eq_add]
    rfl
  constructor
  · intro h
    refine ⟨fun x y => ?_,h.2⟩
    rw [←a,←a]
    exact (show Safe (hermitianShape σ e) g from h.1).form _ _
  rintro ⟨m,n⟩
  exact ⟨(show Safe (hermitianShape σ e) g from
    ⟨fun x y => by rw [a,a,m],fun v => (hermitian_regular e t v).elim⟩),n⟩

theorem symplectic [Finite K] (o : (2:K) ≠ 0) (I : Type v) [Fintype I] :
    Sp K I = elementaryGroup (alternatingShape K) I := by
  apply alternating _ (alternating_regular o)
  intro z
  change z.1 ⬝ᵥ z.2 - 1 * (z.2 ⬝ᵥ z.1) = 0
  rw [one_mul,dotProduct_comm,sub_self]

theorem orthogonal (K : Type u) [Field K] (n : 18 ≤ Fintype.card I) :
    OmegaPlus K I = elementaryGroup (quadraticShape K) I := derived _ n

theorem special_unitary [Finite K] {σ : K ≃+* K} (e : Function.Involutive σ)
    (t : ∃ x, σ x ≠ x) (n : 18 ≤ Fintype.card I) :
    SU I σ e = elementaryGroup (hermitianShape σ e) I :=
  unitary (hermitian_regular e t) n

end QIso.Hyperbolic

