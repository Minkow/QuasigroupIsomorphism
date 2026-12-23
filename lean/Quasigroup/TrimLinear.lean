import Quasigroup.TrimLinearCost

/-! A multiple of four in linear type. At most three coordinates are lost, with index at most the sixth power of the number of vectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
  {k b : ℕ} (e : X ≃ₗ[K] (Fin k → K) × (Fin b → K))
set_option maxHeartbeats 500000

variable [Finite K] [Finite X]

variable {N : Type v} [Group N] {f : N →* (X ≃ₗ[K] X)}

theorem linear (i : Function.Injective f) (all : f.range = LinearEquiv.det.ker) :
    ∃ S : Section N (SpecialLinearGroup (Fin k) K), Function.Injective S.map ∧
      S.domain.index ≤ Nat.card X ^ (2*b) ∧
      ∀ a : S.domain, diag e (S.map a) = f a := by
  have le : (diag e).range ≤ f.range := by rw [all]; exact diag_le e
  obtain ⟨S,j,u,v⟩ := factor i (diag_inj e) le
  exact ⟨S,j,u.le.trans (linear_cost e _ all.le),v⟩

def slots (t : ℕ) := 4*(t/4)

theorem slots_size (t : ℕ) : slots t ≤ t ∧ t ≤ slots t + 3 ∧ 4 ∣ slots t := by
  unfold slots
  exact ⟨by omega,by omega,dvd_mul_right _ _⟩

theorem slim (i : Function.Injective f) (all : f.range = LinearEquiv.det.ker) :
    ∃ (e : X ≃ₗ[K] (Fin (slots (finrank K X)) → K) × (Fin (finrank K X % 4) → K))
      (S : Section N (SpecialLinearGroup (Fin (slots (finrank K X))) K)),
      Function.Injective S.map ∧ S.domain.index ≤ Nat.card X ^ 6 ∧
      ∀ a : S.domain, diag e (S.map a) = f a := by
  letI : FiniteDimensional K X := Module.Finite.of_finite
  let V := (Fin (slots (finrank K X)) → K) × (Fin (finrank K X % 4) → K)
  have sz : finrank K X = finrank K V := by
    unfold V
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
    unfold slots
    omega
  let e := LinearEquiv.ofFinrankEq X V sz
  obtain ⟨S,j,m,t⟩ := linear e i all
  exact ⟨e,S,j,m.trans (Nat.pow_le_pow_right Nat.card_pos (by omega)),t⟩

end QIso.Trim

