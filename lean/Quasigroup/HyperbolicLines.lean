import Quasigroup.HyperbolicIsotropic
import Quasigroup.HyperbolicNorm

/-! In the nonalternating unitary case, all nonsingular lines are conjugate. Only the finite norm calculation and the earlier two-reflection path are needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem twisted_of_nonzero (o : ¬s.Skew) (nz : s.form z z ≠ 0) : Twisted s := by
  by_contra h
  unfold Twisted at h
  push Not at h
  have e := flip s z z
  rw [h] at e
  have t : -s.η = 1 := mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm)
  apply o
  intro b
  change b+s.η*s.σ b = 0
  rw [h,show s.η = -1 by rw [← t,neg_neg],neg_one_mul,add_neg_cancel]

theorem same_field (s : Shape K) (z w : V I K) :
    s.σ (s.form z z / s.form w w) = s.form z z / s.form w w := by
  rw [map_div₀]
  conv_rhs => rw [flip s z z,flip s w w]
  rw [mul_div_mul_left _ _ (neg_ne_zero.mpr s.eta_ne)]

theorem align_line [Finite K] (o : ¬s.Skew) (n : s.form z z ≠ 0) (m : s.form w w ≠ 0) :
    ∃ g : Aut I K, Safe s g ∧ ∃ t : K, t ≠ 0 ∧ g z = t • w := by
  have q := twisted_of_nonzero o n
  obtain ⟨t,i,h⟩ := norm_onto q (div_ne_zero n m) (same_field s z w)
  let B := adjoint s I
  have e : B z z = B (t • w) (t • w) := by
    change s.form z z = s.form _ _
    rw [scale,scale',← mul_assoc,h,div_mul_cancel₀ _ m]
  have p : B.Phase := by
    by_contra a
    obtain ⟨c,nc⟩ := q
    exact nc ((B.no_phase (x := z) n a).2.1 c)
  obtain ⟨g,k,_,u⟩ := B.with_phase (x := z) n e p
  have l : g ∈ full s I := by rw [rank_one o]; exact k
  exact ⟨g,l,t,i,u⟩

end QIso.Hyperbolic

