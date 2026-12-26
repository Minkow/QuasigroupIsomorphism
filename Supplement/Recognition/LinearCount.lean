import Supplement.Recognition.DualCover

/-!
# Recovering field size and dimension from the point count

If N is the number of points, the exact p-part of N minus one is
the matrix field order. We use divisibility directly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem punctured (V : Type v) [AddCommGroup V] [Finite V] :
    Nat.card {x : V // x ≠ 0} = Nat.card V - 1 := by
  letI := Fintype.ofFinite V
  change Nat.card {x : V // ¬ x = 0} = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : V => x = 0),
    Fintype.card_subtype_eq]

theorem ordinary_card (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Nat.card (OrdinaryPoint K V) * (Nat.card K - 1) + 1 = Nat.card V := by
  have e := Point.count K (fun _ : V => True) (fun _ _ => trivial)
  simp only [and_true,Nat.card_units] at e
  rw [punctured] at e
  exact (congrArg (· + 1) e.symm).trans (Nat.sub_add_cancel Nat.card_pos)

theorem ordinary_lt (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Nat.card (OrdinaryPoint K V) < Nat.card V := by
  let j (X : OrdinaryPoint K V) : {v : V // v ≠ 0} := ⟨X.vec,X.nz⟩
  have t := Nat.card_le_card_of_injective j (fun _ _ e => Point.vec_injective
    (congrArg Subtype.val e))
  rw [punctured] at t
  have a : 0 < Nat.card V := Nat.card_pos
  omega

theorem dual_count (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V] :
    Nat.card (OrdinaryPoint K (Dual K V)) = Nat.card (OrdinaryPoint K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := dual_finite K V
  have eq := Nat.card_congr (LinearEquiv.ofFinrankEq (Dual K V) V Subspace.dual_finrank_eq).toEquiv
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt (Finite.one_lt_card (α := K)))
  exact Nat.add_right_cancel ((ordinary_card K (Dual K V)).trans (eq.trans (ordinary_card K V).symm))

theorem ordinary_formula (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    let N := Nat.card (OrdinaryPoint K V)
    N * (Nat.card K - 1) + 1 = Nat.card K ^ finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  rw [←Module.natCard_eq_pow_finrank (K := K) (V := V)]
  exact ordinary_card K V

theorem exact_part {N q d p : ℕ} (a : 1 < p) (b : p ∣ q) (t : 1 < q) (k : 1 < d)
    (pos : 0 < N) (h : N * (q-1) + 1 = q^d) : q ∣ N-1 ∧ ¬ q*p ∣ N-1 := by
  have m := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  rw [Nat.mul_sub,mul_one] at h
  have e : q*N = q^d + (N-1) := by rw [Nat.mul_comm q N]; omega
  have u : q ∣ N-1 := (Nat.dvd_add_iff_right (dvd_pow_self q (show d ≠ 0 by omega))).mpr
    (e ▸ dvd_mul_right q N)
  refine ⟨u,fun f => ?_⟩
  have r : q*p ∣ q^d := by
    apply dvd_trans _ (Nat.pow_dvd_pow q (show 2 ≤ d from k))
    rw [pow_two]
    exact Nat.mul_dvd_mul_left _ b
  have n := (Nat.mul_dvd_mul_iff_left (show 0 < q by omega)).mp
    (show q*p ∣ q*N by rw [e]; exact dvd_add r f)
  have one := (Nat.dvd_sub_iff_right (show 1 ≤ N from pos) n).mp (b.trans u)
  exact a.ne' (Nat.dvd_one.mp one)

theorem field_of_part {N p q r : ℕ} (a : ∃ i > 0, q = p^i) (b : ∃ j > 0, r = p^j)
    (u : q ∣ N ∧ ¬ q*p ∣ N) (v : r ∣ N ∧ ¬ r*p ∣ N) : q = r := by
  obtain ⟨i,_,rfl⟩ := a
  obtain ⟨j,_,rfl⟩ := b
  rw [←pow_succ] at u v
  rcases lt_trichotomy i j with h|h|h
  · exact (u.2 ((Nat.pow_dvd_pow p h).trans v.1)).elim
  · rw [h]
  exact (v.2 ((Nat.pow_dvd_pow p h).trans u.1)).elim

theorem ordinary_parameters (p : ℕ) [Fact p.Prime] [Finite K] [CharP K p] [Finite V]
    (hi : 2 < finrank K V)
    {L W : Type w} [Field L] [AddCommGroup W] [Module L W] [Finite L] [CharP L p] [Finite W]
    (hj : 2 < finrank L W)
    (eq : Nat.card (OrdinaryPoint K V) = Nat.card (OrdinaryPoint L W)) :
    Nat.card K = Nat.card L ∧ finrank K V = finrank L W := by
  letI := ordinary_nonempty hi
  have a := field_power (K := K) p
  have b := field_power (K := L) p
  have d : p ∣ Nat.card K := by obtain ⟨i,t,e⟩ := a; rw [e]; exact dvd_pow_self _ t.ne'
  have e : p ∣ Nat.card L := by obtain ⟨i,t,e⟩ := b; rw [e]; exact dvd_pow_self _ t.ne'
  have u := ordinary_formula K V
  have v := ordinary_formula L W
  dsimp only at u v
  rw [←eq] at v
  have t := (Fact.out : p.Prime).one_lt
  have k := field_of_part a b (exact_part t d Finite.one_lt_card (by omega) Nat.card_pos u)
    (exact_part t e Finite.one_lt_card (by omega) Nat.card_pos v)
  rw [←k] at v
  exact ⟨k,Nat.pow_right_injective Finite.one_lt_card (u.symm.trans v)⟩

end QIso.Supplement.Recognition
