import Quasigroup.LocatedScope

/-! Count orbit parameters at the precise scale of the active subtable. The lower bound on growth applies also to singleton marks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

/-- The convention at zero also handles the return of an empty refreshed mark. -/
theorem logCount_nonneg (n : ℕ) : 0 ≤ Real.logb 2 n := by
  rcases n.eq_zero_or_pos with rfl|h
  · simp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem logCount_mono {m n : ℕ} (h : m ≤ n) :
    Real.logb 2 m ≤ Real.logb 2 n := by
  rcases m.eq_zero_or_pos with rfl|p
  · simpa using logCount_nonneg n
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast p) (by exact_mod_cast h)

theorem logCount_mul {m n : ℕ} (p : 0 < m) (q : 0 < n) :
    Real.logb 2 ((m*n:ℕ):ℝ) = Real.logb 2 m + Real.logb 2 n := by
  push_cast
  exact Real.logb_mul (by positivity) (by positivity)

theorem logCount_pow (m n : ℕ) :
    Real.logb 2 ((m^n:ℕ):ℝ) = n * Real.logb 2 m := by
  rw [Nat.cast_pow,Real.logb_pow]

theorem logCount_two (n : ℕ) : Real.logb 2 ((2^n:ℕ):ℝ) = n := by
  rw [logCount_pow]
  norm_num [Real.logb_self_eq_one]

namespace Stage
variable (H : Stage P) (A : Finset H.Orbits)

def level := Real.logb 2 H.S.card

theorem gain_nonneg : 0 ≤ H.gain A :=
  sub_nonneg.mpr (logCount_mono (card_le_card (H.contains A)))

theorem mark_log : Real.logb 2 A.card ≤ H.gain A := by
  rcases A.eq_empty_or_nonempty with rfl|a
  · simpa using H.gain_nonneg ∅
  have c := H.count_names (T := A) (D := A) fun i hi => by
    obtain ⟨x,rfl⟩ := H.onto i
    exact ⟨x,H.contains_name hi,rfl⟩
  have s := logCount_mono c
  rw [logCount_mul (card_pos.mpr a) H.positive] at s
  exact le_sub_iff_add_le.mpr s

theorem outside (out : H.root ∉ A) (ne : A.Nonempty) : 1 ≤ H.gain A := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨x,rfl⟩ := H.onto i
  have a : x ∉ H.S := fun h => out ((H.root_iff x).mpr h ▸ hi)
  have b := P.doubling H.S _ H.closed (H.saturated A) (H.contains A) (H.contains_name hi) a
  have w := logCount_mono b
  rw [logCount_mul (by decide) H.positive,Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num)] at w
  exact le_sub_iff_add_le.mpr w

theorem scope_log :
    Real.logb 2 (Fintype.card (H.scope A).Orbits) ≤ H.gain A := by
  have e := (H.scope A).location H.positive (H.includeScope A).size.ge
  rw [Fintype.card_coe] at e
  exact e

theorem expansion_le {B : Finset H.Orbits} (le : B ⊆ A) :
    H.spanned B ⊆ H.spanned A := fun _ h =>
  H.member.mpr (P.gen_mono (fun _ t => Or.imp_right (@le _) t) (H.member.mp h))

end Stage

end QIso.Geometry

