import Quasigroup.DeletedSearch

/-! A three-cycle on unmarked letters fixes the marker. Its
difference is supported on the three letters and records a chosen contrast. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short Finset
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]
  {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} {W : Submodule (ZMod p) V}
  {A : Finset I} {i j k l : I} {x : Space p I}


theorem margin (p b : ℕ) (hp : 2 ≤ p) (h : 12*p ≤ b) :
    ∃ k, p ∣ k ∧ b ≤ 3*k ∧ 2*k+4 ≤ b := by
  refine ⟨p*((b+3*p-1)/(3*p)),dvd_mul_right _ _,?_⟩
  have a := Nat.div_add_mod (b+3*p-1) (3*p)
  have d := Nat.mod_lt (b+3*p-1) (show 0 < 3*p by omega)
  rw [mul_assoc] at a
  omega

def Rich (H : Subgroup G) (Q : Space p I →ₗ[ZMod p] V) :=
  ∀ σ : Equiv.Perm I, σ.sign = 1 → ∃ g ∈ H, ∀ x : Space p I,
    ∃ y : Space p I, (∀ i, y.val (σ i) = x.val i) ∧ Q y = g • Q x

def round (i j k : I) : Equiv.Perm I := Equiv.swap i j * Equiv.swap j k

omit [Fintype I] in
theorem round_hit (i : I) (h : i ≠ j) (a : i ≠ k) : round i j k i = j := by
  rw [round,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne h a,Equiv.swap_apply_left]

omit [Fintype I] in
theorem round_miss {z : I} (a : z ≠ i) (b : z ≠ j) (c : z ≠ k) : round i j k z = z := by
  rw [round,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne b c,
    Equiv.swap_apply_of_ne_of_ne a b]

theorem round_mark (a : i ∉ A) (b : j ∉ A) (c : k ∉ A) (d : p ∣ A.card) (z : I) :
    (mark p A d).val (round i j k z) = (mark p A d).val z := by
  by_cases hz : z ∈ A
  · rw [round_miss (i := i) (j := j) (k := k) (fun e => a (e ▸ hz)) (fun e => b (e ▸ hz)) (fun e => c (e ▸ hz))]
  rw [(absent A d z).mpr hz,absent]
  intro h
  have e := round_miss (i := i) (j := j) (k := k) (z := round i j k z) (fun e => a (e ▸ h))
    (fun e => b (e ▸ h)) (fun e => c (e ▸ h))
  exact hz ((round i j k).injective e ▸ h)

end QIso.CyclicScan.Deleted
