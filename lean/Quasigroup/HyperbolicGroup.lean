import Quasigroup.HyperbolicFree

/-! The generated subgroup fixes all previously removed vectors and consists of ambient isometries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem safe (m : g ∈ group s S) : Safe s g := by
  unfold group at m
  induction m using Subgroup.closure_induction with
  | mem _ e =>
    obtain ⟨_,_,_,_,t,rfl⟩ := e
    exact t.safe
  | one => exact .one
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv

theorem fixes (s : Shape K) (S : List (V I K)) : group s S ≤ fixed S := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,_,a,b,t,rfl⟩
  exact fixed_iff.mpr fun z u => t.fix (a z u) (b z u)

theorem still (m : g ∈ group s S) (a : Free s S u) : Free s S (g u) := by
  intro z h
  have e := (safe m).form u z
  rw [fixed_iff.mp (fixes s S m) z h] at e
  exact e.trans (a _ h)

theorem shrink {T : List (V I K)} (sub : ∀ x, Free s T x → Free s S x) :
    group s T ≤ group s S := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,_,a,b,t,rfl⟩
  exact t.mem (sub _ a) (sub _ b)

omit [Fintype I] in
theorem two_iff : g ∈ fixed [a,b] ↔ g a = a ∧ g b = b := by simp [fixed_iff]

omit [Fintype I] in
theorem residual_iff : h⁻¹*g ∈ fixed [a,b] ↔ g a = h a ∧ g b = h b := by
  have step (x : V I K) : (h⁻¹*g) x = x ↔ g x = h x := by
    rw [← h.injective.eq_iff]
    change h (h⁻¹ (g x)) = _ ↔ _
    rw [cancel]
  rw [two_iff,step,step]

end QIso.Hyperbolic

