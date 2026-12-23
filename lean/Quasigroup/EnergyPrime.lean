import Quasigroup.EnergyConcentration
import Mathlib.Data.Nat.Squarefree

/-! Escape a proper subgroup by a prime-order point. Only square-freeness of an annihilator is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  (H : AddSubgroup A) {m : ℕ}

theorem bezout {x : A} {p q : ℕ} (h : p.Coprime q) (a : p • x ∈ H) (b : q • x ∈ H) :
    x ∈ H := by
  obtain ⟨u,v,r⟩ := h.isCoprime
  have e : (u*(p:ℤ)+v*(q:ℤ)) • x ∈ H := by
    rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul]
    exact H.add_mem (H.zsmul_mem a u) (H.zsmul_mem b v)
  rwa [r,one_smul] at e

theorem escape (s : Squarefree m) {x : A} (k : m • x = 0) (a : x ∉ H) :
    ∃ p : ℕ, p.Prime ∧ ∃ y : A, p • y = 0 ∧ y ∉ H := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    have n : m ≠ 1 := by
      rintro rfl
      rw [one_smul] at k
      exact a (k.symm ▸ H.zero_mem)
    obtain ⟨p,b,d⟩ := Nat.exists_prime_and_dvd n
    let q := m/p
    have v : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero s.ne_zero) b.one_lt
    have t : p*q = m := Nat.mul_div_cancel' d
    have r : Squarefree (p*q) := t.symm ▸ s
    by_cases e : q • x ∈ H
    · have z : p • x ∉ H := fun w => a (bezout H (Nat.coprime_of_squarefree_mul r) w e)
      exact ih q v (s.squarefree_of_dvd (Nat.div_dvd_of_dvd d))
        (x := p • x) (by rw [← mul_smul,mul_comm,t,k]) z
    exact ⟨p,b,q • x,by rw [← mul_smul,t,k],e⟩

theorem free_line {p : ℕ} (h : p.Prime) {x : A} (k : p • x = 0) (a : x ∉ H) :
    Disjoint H (AddSubgroup.zmultiples x) := by
  rw [AddSubgroup.disjoint_def]
  intro y v e
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp e
  by_cases d : p ∣ n.natAbs
  · obtain ⟨j,w⟩ := Int.natCast_dvd.mpr d
    rw [w,mul_comm,mul_smul,natCast_zsmul,k,smul_zero]
  have b : n.natAbs • x ∈ H := by
    rcases Int.natAbs_eq n with r|r
    · rwa [r,natCast_zsmul] at v
    rw [r,neg_smul,natCast_zsmul] at v
    exact H.neg_mem_iff.mp v
  exact (a (bezout H (h.coprime_iff_not_dvd.mpr d) (k.symm ▸ H.zero_mem) b)).elim

end QIso.Energy

