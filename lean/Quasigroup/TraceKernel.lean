import Quasigroup.RegularFlag

/-! In the ith pass the coefficient pairing removes exactly the
components of multiplicity divisible by p^i but not by p^(i+1).
It suffices to restrict both inputs to the current space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w t
variable {p : ℕ} [Fact p.Prime]
    {R : Type u} [Ring R] {ν : Type v} [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : ι → Type t} [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    {m : ι → ℕ} {n : ℕ}

namespace Diagram
variable (D : Diagram p R ν K m n)

theorem vanishing {i r : ℕ} (h : p^i ∣ r) :
    ((r / p^i : ℕ) : ZMod p) = 0 ↔ p^(i+1) ∣ r := by
  rw [ZMod.natCast_eq_zero_iff,pow_succ,← Nat.mul_dvd_mul_iff_left
    (pow_pos (Fact.out : p.Prime).pos i),Nat.mul_div_cancel' h]

theorem downward (i : ℕ) : D.stage (i+1) ⊆ D.stage i :=
  fun _ hx j miss => hx j (fun t => miss ((pow_dvd_pow _ (Nat.le_succ i)).trans t))

theorem invisible (i : ℕ) (x : R) (hx : x ∈ D.stage (i+1)) (y : R) : D.test i x y = 0 := by
  rw [D.formula i x (D.downward i hx) y]
  apply sum_eq_zero
  intro j hj
  by_cases t : p^(i+1) ∣ D.mult j
  · rw [(vanishing (mem_filter.mp hj).2).mpr t,zero_mul]
  rw [hx j t,zero_mul,Matrix.trace_zero,map_zero,neg_zero,mul_zero]

theorem probe (i : ℕ) (x : R) (hx : x ∈ D.stage i) (j : ι)
    (live_j : p^i ∣ D.mult j) (M : Matrix (Fin (m j)) (Fin (m j)) (K j)) :
    ∃ y ∈ D.stage i, D.test i x y =
      ((D.mult j / p^i : ℕ) : ZMod p) *
        (-Algebra.trace (ZMod p) (K j) (D.π x j * M).trace) := by
  obtain ⟨y,hy⟩ := D.onto (Function.update (0 : Blocks K m) j M)
  refine ⟨y,?_,?_⟩
  · intro k gone
    have ne : k ≠ j := fun e => gone (e.symm ▸ live_j)
    rw [hy,Function.update_of_ne ne]
    rfl
  rw [D.formula i x hx y,sum_eq_single j]
  · rw [hy,Function.update_self]
  · intro k _ ne
    rw [hy,Function.update_of_ne ne,Pi.zero_apply,mul_zero,Matrix.trace_zero,map_zero,neg_zero,
      mul_zero]
  exact fun h => (h (mem_filter.mpr ⟨mem_univ _,live_j⟩)).elim

theorem kernel (i : ℕ) (x : R) :
    x ∈ D.stage (i+1) ↔ x ∈ D.stage i ∧ ∀ y ∈ D.stage i, D.test i x y = 0 := by
  refine ⟨fun h => ⟨D.downward i h,fun y _ => D.invisible i x h y⟩,?_⟩
  rintro ⟨hx,van⟩ j missing
  by_cases live_j : p^i ∣ D.mult j
  · letI := FiniteDimensional.of_fintype_basis (D.b j)
    apply separate (p := p)
    intro M
    obtain ⟨y,hy,t⟩ := D.probe i x hx j live_j M
    rw [van y hy,eq_comm,mul_eq_zero,neg_eq_zero,vanishing live_j] at t
    exact t.resolve_left missing
  exact hx j live_j

end Diagram
end QIso.Multiplicity
