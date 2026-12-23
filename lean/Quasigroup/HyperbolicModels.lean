import Quasigroup.HyperbolicUnitary

/-! The three split models in familiar coordinates. Omega is defined as the derived subgroup of the full quadratic isometry group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def alternatingShape (K : Type u) [Field K] : Shape K :=
  ⟨RingEquiv.refl _,fun _ => rfl,1,one_mul _⟩

def quadraticShape (K : Type u) [Field K] : Shape K :=
  ⟨RingEquiv.refl _,fun _ => rfl,-1,neg_one_mul _ |>.trans (neg_neg _)⟩

def hermitianShape (σ : K ≃+* K) (e : Function.Involutive σ) : Shape K :=
  ⟨σ,e,-1,by rw [map_neg,map_one,neg_one_mul,neg_neg]⟩

theorem hermitian_regular {σ : K ≃+* K} (e : Function.Involutive σ)
    (t : ∃ x, σ x ≠ x) : ¬(hermitianShape σ e).Skew := by
  intro h
  obtain ⟨x,n⟩ := t
  exact n (h.identity x)

theorem alternating_regular (o : (2:K) ≠ 0) : ¬(alternatingShape K).Skew := by
  intro h
  have e : (1:K) + 1 = 0 := by simpa [alternatingShape,Shape.star] using h 1
  exact o (one_add_one_eq_two.symm.trans e)

theorem quadratic_skew (K : Type u) [Field K] : (quadraticShape K).Skew := by
  intro x
  change x + -1*x = 0
  rw [neg_one_mul,add_neg_cancel]

theorem quadratic_iff : g ∈ full (quadraticShape K) I ↔ ∀ z, singular (g z) = singular z := by
  constructor
  · exact fun (p : Safe (quadraticShape K) g) => p.quad (quadratic_skew _)
  intro e
  refine (show Safe (quadraticShape K) g from ⟨?_,fun _ => e⟩)
  intro x y
  have h := e (x+y)
  rw [map_add,polar (quadratic_skew _),polar (quadratic_skew _) x,e,e,add_right_inj] at h
  exact h

theorem alternating_iff (o : (2:K) ≠ 0) : g ∈ full (alternatingShape K) I ↔
    ∀ x y, (g x).1 ⬝ᵥ (g y).2 - (g x).2 ⬝ᵥ (g y).1 = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1 := by
  have a (x y : V I K) : (alternatingShape K).form x y = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1 := by
    change _ - 1 * _ = _
    rw [one_mul]
    rfl
  constructor
  · intro t x y
    rw [←a,←a]
    exact (show Safe (alternatingShape K) g from t).form x y
  exact fun h => (show Safe (alternatingShape K) g from
    ⟨fun x y => by rw [a,a,h],fun v => (alternating_regular o v).elim⟩)

end QIso.Hyperbolic

