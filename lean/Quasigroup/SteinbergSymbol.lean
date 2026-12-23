import Mathlib.FieldTheory.Finite.Basic

/-! A bimultiplicative pairing of the units of a finite field vanishing on complementary pairs is trivial. The proof uses an injection of a coset into a proper subset of the subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
universe u v w
variable {K : Type u} [Field K] [Finite K] {G : Type w} [Group G]
set_option maxHeartbeats 400000


structure Symbol (K : Type u) [Field K] (G : Type w) [Group G] where
  value : Kˣ → Kˣ → G
  left : ∀ s t r, value (s*t) r = value s r * value t r
  right : ∀ s t r, value s (t*r) = value s t * value s r
  sum : ∀ s t : Kˣ, (s:K)+t=1 → value s t = 1

namespace Symbol
variable (B : Symbol K G)
omit [Finite K] in
theorem powers (g : Kˣ) (m n : ℕ) : B.value (g^m) (g^n) = B.value g g ^ (m*n) := by
  have a : ∀ y : Kˣ, B.value 1 y = 1 := by
    intro y
    exact mul_left_cancel (((B.left 1 1 y).symm.trans (by rw [one_mul])).trans
      (mul_one (B.value 1 y)).symm)
  have b : B.value g 1 = 1 := by
    exact mul_left_cancel (((B.right g 1 1).symm.trans (by rw [one_mul])).trans
      (mul_one (B.value g 1)).symm)
  have w : B.value g (g^n) = B.value g g ^ n := by
    induction n with
    | zero => rw [pow_zero,b,pow_zero]
    | succ n ih => rw [pow_succ,B.right,ih,pow_succ]
  induction m with
  | zero => rw [pow_zero,a,zero_mul,pow_zero]
  | succ m ih => rw [pow_succ,B.left,ih,w,Nat.succ_mul,pow_add]

theorem diagonal (g : Kˣ) (gen : ∀ y : Kˣ, y ∈ Submonoid.powers g) :
    B.value g g = 1 := by
  by_contra ne
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  have avoid (m : ℕ) : ¬ p ∣ p*m+1 := by
    intro h
    have u : p ∣ p*m := dvd_mul_right _ _
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right u).mpr h)
  let S := {s : Kˣ // ∃ m : ℕ, g^(p*m) = s}
  have comp (x : S) : ∃ y : S, (g:K)*x.val + y.val = 1 := by
    obtain ⟨m,e⟩ := x.property
    have v : g^(p*m+1) = g*x.val := by rw [pow_succ',e]
    have u : 1-(g:K)*x.val ≠ 0 := by
      intro no
      have r : g^(p*m+1) = 1 := v.trans (Units.ext (sub_eq_zero.mp no).symm)
      have z := B.powers g (p*m+1) 1
      rw [pow_one,r,mul_one] at z
      have one : B.value 1 g = 1 := by simpa using B.powers g 0 1
      exact avoid m (div.trans (orderOf_dvd_of_pow_eq_one (z.symm.trans one)))
    let y : Kˣ := Units.mk0 _ u
    have eq : (g:K)*x.val + y = 1 := by change _ + (1-(g:K)*x.val) = 1; abel
    obtain ⟨n,f⟩ := (Submonoid.mem_powers_iff y g).mp (gen y)
    have z := B.powers g (p*m+1) n
    rw [v,f,B.sum _ _ eq] at z
    have d := div.trans (orderOf_dvd_of_pow_eq_one z.symm)
    obtain ⟨k,hk⟩ := (hp.dvd_mul.mp d).resolve_left (avoid m)
    exact ⟨⟨y,k,hk ▸ f⟩,eq⟩
  choose nextPoint eq using comp
  have inj : Function.Injective nextPoint := by
    intro x y h
    have z := eq x
    rw [h] at z
    exact Subtype.ext (Units.ext (mul_left_cancel₀ g.ne_zero
      (add_right_cancel (z.trans (eq y).symm))))
  obtain ⟨x,e⟩ := Finite.surjective_of_injective inj (⟨1,0,by simp⟩ : S)
  have h := eq x
  rw [e] at h
  exact mul_ne_zero g.ne_zero x.val.ne_zero (add_right_cancel (h.trans (zero_add (1:K)).symm))

theorem trivial (x y : Kˣ) : B.value x y = 1 := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff x g).mp (gen x)
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff y g).mp (gen y)
  rw [B.powers,B.diagonal g gen,one_pow]

end Symbol

end QIso.Steinberg

