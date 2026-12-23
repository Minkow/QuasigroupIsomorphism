import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-! The first surviving coefficient in prime characteristic.
All normalizations and all divisions of multiplicities are done
before reduction to the prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v
variable {p : ℕ} [Fact p.Prime] {ι : Type u}

section General
variable {F : Type v} [CommRing F]

theorem two (f g : F[X]) :
    (f*g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [coeff_mul,show (antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} from by decide]
  simp

theorem first_power (f : F[X]) (h : f.coeff 0 = 1) (n : ℕ) :
    (f^n).coeff 0 = 1 ∧ (f^n).coeff 1 = (n:F)*f.coeff 1 := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ,two,ih.1,h,ih.2,one_mul,mul_one,Nat.cast_succ,add_mul,one_mul,add_comm]
    simp [coeff_mul,ih.1,h]

theorem first_product (f : ι → F[X]) (s : Finset ι) (h : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧
    (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,sum_insert hi,two,h i (mem_insert_self _ _),a,b,one_mul,mul_one,
      add_comm (f i |>.coeff 1)]
    simp [coeff_mul,a,h i (mem_insert_self _ _)]

end General

theorem read (f : (ZMod p)[X]) (i : ℕ) : (f^(p^i)).coeff (p^i) = f.coeff 1 := by
  have eq : frobenius (ZMod p) p = 1 := RingHom.ext (fun x => ZMod.pow_card x)
  rw [← map_expand_pow_char p f i,eq,one_pow]
  change (Polynomial.map (RingHom.id _) _).coeff _ = _
  rw [Polynomial.map_id,coeff_expand (pow_pos (Fact.out : p.Prime).pos _),
    if_pos (dvd_refl _),Nat.div_self (pow_pos (Fact.out : p.Prime).pos _)]

theorem coefficient (f : ι → (ZMod p)[X]) (s : Finset ι) (m : ι → ℕ)
    (one : ∀ j ∈ s, (f j).coeff 0 = 1) (i : ℕ) (active : ∀ j ∈ s, p^i ∣ m j) :
    (∏ j ∈ s, f j^(m j)).coeff (p^i) =
      ∑ j ∈ s, ((m j / p^i : ℕ) : ZMod p) * (f j).coeff 1 := by
  let g := fun j => f j ^ (m j / p^i)
  have z : ∏ j ∈ s, f j ^ m j = (∏ j ∈ s, g j) ^ (p^i) := by
    rw [← Finset.prod_pow]
    apply prod_congr rfl
    intro j hj
    unfold g
    rw [← pow_mul,Nat.div_mul_cancel (active _ hj)]
  rw [z,read,(first_product g s
    (fun j hj => (first_power _ (one j hj) _).1)).2]
  exact sum_congr rfl (fun j hj => (first_power _ (one j hj) _).2)

end QIso.Multiplicity
