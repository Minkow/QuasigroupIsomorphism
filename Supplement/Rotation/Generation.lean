import Supplement.Rotation.Braid

/-!
# Recovering a root group over a finite field
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}
variable {g : SpecialLinearGroup N K} {σ : Equiv.Perm N} {f : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)} {a : Kˣ}

theorem iterate (e : i ≠ j) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    {x : K} (nz : x ≠ 0) (seed : move K e x ∈ H)
    (step : ∀ b : K, move K e b ∈ H → move K e (a*b) ∈ H) :
    ∀ b : K, move K e b ∈ H := by
  have all (n : ℕ) : move K e ((a : K)^n*x) ∈ H := by
    induction n with
    | zero => rwa [pow_zero,one_mul]
    | succ n ih => rw [pow_succ',mul_assoc]; exact step _ ih
  intro b
  by_cases h : b = 0
  · rw [h,LinearPair.zero]; exact H.one_mem
  obtain ⟨n,t⟩ := (Submonoid.mem_powers_iff _ _).mp (gen (Units.mk0 (b/x) (div_ne_zero h nz)))
  have l : (a : K)^n = b/x := by rw [←Units.val_pow_eq_pow_val,t]; rfl
  have p := all n
  rwa [l,div_mul_cancel₀ _ nz] at p

theorem twice (e : i ≠ j) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    (sq : (a : K)^2 = 4) (seed : move K e 4 ∈ H) : ∀ b : K, move K e b ∈ H := by
  apply iterate e gen (sq ▸ pow_ne_zero 2 a.ne_zero) seed
  intro b h
  have d : move K e (2*b) ∈ H := by rw [two_mul,←Steinberg.add_move]; exact H.mul_mem h h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (a : K)^2 = (2 : K)^2 by rw [sq]; norm_num) with u|u
  · rwa [u]
  rw [u,neg_mul,←zero_sub]
  exact SL.subtract e (by rw [LinearPair.zero]; exact H.one_mem) d

theorem back (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) {x b : K}
    (s : rot jk x ∈ H) (h : move K ik.symm b ∈ H) : move K ij.symm b ∈ H := by
  rw [←H.mul_mem_cancel_left s,forward ij jk ik]
  exact H.mul_mem h s

theorem rotations (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a) (sq : (a : K)^2 ≠ 4)
    (r : rot ij (a : K) ∈ H) (s : rot jk (a : K) ∈ H) : ∀ b : K, move K ij.symm b ∈ H := by
  have seed := H.mul_mem (H.mul_mem r s) r
  rw [braid ij jk ik] at seed
  have h := (H.mul_mem_cancel_right (H.mul_mem (H.mul_mem s r) s)).mp seed
  have z : (a : K)*(2-a) ≠ 0 := by
    apply mul_ne_zero a.ne_zero (sub_ne_zero.mpr _)
    intro e
    apply sq
    rw [←e]
    norm_num
  intro b
  apply back ij jk ik s
  refine iterate ik.symm gen z h ?_ b
  intro t m
  have n : move K ij.symm (-t) ∈ H := by
    rw [←zero_sub]
    exact SL.subtract ij.symm (by rw [LinearPair.zero]; exact H.one_mem) (back ij jk ik s m)
  have q := H.mul_mem s m
  rw [scale ij jk ik] at q
  exact (H.mul_mem_cancel_left n).mp ((H.mul_mem_cancel_right s).mp q)

end QIso.Supplement.Rotation
