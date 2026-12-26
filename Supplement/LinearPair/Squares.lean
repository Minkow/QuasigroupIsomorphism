import Supplement.LinearPair.Roots

/-!
# Recovering a complete elementary subgroup by square multipliers

Conjugating by a compensating diagonal scales a root by a square.
In odd characteristic every field element is a difference of two
squares. In a finite field of characteristic two every element is
itself a square.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}

theorem difference [Finite K] (x : K) : ∃ a b : K, a^2 - b^2 = x := by
  by_cases h : (2 : K) = 0
  · have inj : Function.Injective (fun y : K => y^2) := by
      intro a b e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with q|q
      · exact q
      rw [q]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [←two_mul,h,zero_mul])
    obtain ⟨u,k⟩ := Finite.surjective_of_injective inj x
    exact ⟨u,0,by rw [sq (0:K),zero_mul,sub_zero]; exact k⟩
  exact ⟨(x+1)/2,(x-1)/2,by field_simp; ring⟩

variable {d : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

theorem subtract (e : i ≠ j) {a b : K}
    (t : move K e a ∈ H) (u : move K e b ∈ H) : move K e (a-b) ∈ H := by
  rw [←H.mul_mem_cancel_right u,Steinberg.add_move,sub_add_cancel]
  exact t

theorem scale (e : i ≠ j) {a : K} (k : a ≠ 0)
    (h : d.val = _root_.Matrix.diagonal (balance i j a)) (m : d ∈ H)
    {x : K} (v : move K e x ∈ H) (r : ℕ) : move K e ((a^r)^2*x) ∈ H := by
  have l : (d^r).val = _root_.Matrix.diagonal ((balance i j a)^r) := by
    rw [SpecialLinearGroup.coe_pow,h,_root_.Matrix.diagonal_pow]
  have u := diagonal_action l e x ((a^r)^2) (by
    simp only [Pi.pow_apply,balance,ite_true,if_neg e.symm,inv_pow]
    rw [sq,mul_inv_cancel_right₀ (pow_ne_zero r k)])
  have q := H.pow_mem m r
  exact (H.mul_mem_cancel_right q).mp (u ▸ H.mul_mem q v)

theorem fill [Finite K] (e : i ≠ j) {a : Kˣ} (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    (h : d.val = _root_.Matrix.diagonal (balance i j (a:K))) (m : d ∈ H)
    {x : K} (nz : x ≠ 0) (v : move K e x ∈ H) : ∀ c : K, move K e c ∈ H := by
  have sqr (b : K) : move K e (b^2*x) ∈ H := by
    by_cases z : b = 0
    · rw [z,sq,zero_mul,zero_mul,LinearPair.zero]; exact H.one_mem
    obtain ⟨r,t⟩ := (Submonoid.mem_powers_iff _ _).mp (gen (Units.mk0 b z))
    have u : (a : K)^r = b := by rw [←Units.val_pow_eq_pow_val,t]; rfl
    rw [←u]
    exact scale e a.ne_zero h m v r
  intro c
  obtain ⟨l,r,t⟩ := difference (c/x)
  have s := subtract e (sqr l) (sqr r)
  rwa [←sub_mul,t,div_mul_cancel₀ _ nz] at s

end QIso.Supplement.SL
