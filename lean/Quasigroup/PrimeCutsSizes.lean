import Quasigroup.PrimeCutsMultiplier
import Quasigroup.TrimTarget

/-! The remaining central-extension input is stated on the four named high-rank groups. It requires no choice of a lift or of a covering map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Trim Parabolic Hyperbolic Matrix
variable {Y : Type u} [Group Y] {K : Type u} [Field K] {s : Shape K}
  {p n m : ℕ}

structure Multipliers : Prop where
  linear : ∀ (K : Type u) [Field K] [Finite K] (n : ℕ), 18 ≤ n →
    Closed (SpecialLinearGroup (Fin n) K)
  symp : ∀ (K : Type u) [Field K] [Finite K] (n : ℕ), 18 ≤ n → (2 : K) ≠ 0 →
    AtMostTwo (Sp K (Fin n))
  orth : ∀ (K : Type u) [Field K] [Finite K] (n : ℕ), 18 ≤ n →
    AtMostTwo (OmegaPlus K (Fin n))
  unitary : ∀ (K : Type u) [Field K] [Finite K] (n : ℕ), 18 ≤ n →
    ∀ (σ : K ≃+* K) (e : Function.Involutive σ), (∃ z, σ z ≠ z) →
      AtMostTwo (SU (Fin n) σ e)

theorem Multipliers.split [Finite K] (law : Multipliers.{u}) (h : Standard s)
    (r : 18 ≤ n) : AtMostTwo (elementaryGroup s (Fin n)) := by
  rcases Axes.name h r with ⟨t,x⟩|t|⟨σ,e,m,t⟩
  · rw [t]; exact law.symp K n r x
  · rw [t]; exact law.orth K n r
  rw [t]; exact law.unitary K n r σ e m

theorem sign [CharP K p] (h : Standard s) (eq : p = 2) : s.η = -1 := by
  subst p
  rcases h with ⟨e,_⟩|t|⟨_,t⟩
  · exact (e (by simpa using CharP.cast_eq_zero K 2)).elim
  · rw [t]; rfl
  exact t

structure Lift (Y : Type u) [Group Y] (p a b : ℕ) extends Double Y where
  factors : Nonempty (Cover.Factor toDouble.L p a b)

end QIso.PrimeCuts

