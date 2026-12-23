import Quasigroup.ThinningWalk

/-! Termination at the first crossing. Only the initial set can be small on the primal side. The next intersection is always much larger than that threshold. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}
variable [Fact p.Prime] (L : List (X →+ ZMod p)) (xs : List X)
variable [Module (ZMod p) X]
  (full : ∀ y, y ∈ L) (all : ∀ x, x ∈ xs)
  (w : 0 < W) (prime : p ≤ 2^W) (ratio : Ratio η d a b)
  (margin : 10*(W:ℝ) ≤ η*d) (ambient : (Fintype.card X:ℝ) ≥ 2^(20*η*d))

def Seed (p a b W l : ℕ) :=
  A.Nonempty ∧ start W l < loss A ∧ (tiny A a b = true → p^(W*l) ≤ A.card)

include full all w prime ratio margin ambient in
theorem finish (gas : ℕ) (v : 1 ≤ l) (seed : Seed A p a b W l)
    (enough : η*d/10 ≤ (3/2:ℝ)^gas*loss A) :
    ∃ path flag, walk L xs a b W l gas A = some (path,flag) ∧
      Complete A L W l d gas η path flag := by
  induction gas using Nat.strong_induction_on generalizing A l with
  | h gas ih =>
    rw [walk.eq_def]
    obtain ⟨ne,big,y⟩ := seed
    by_cases s : tiny A a b = true
    · rw [if_pos s]
      exact ⟨[],.primal,rfl,Nat.zero_le _,y s,(tiny_iff A ratio).mp s⟩
    rw [if_neg s]
    by_cases q : cross A a b = true
    · rw [if_pos q]
      have r := (tiny_iff A ratio).not.mp s
      exact ⟨[],.middle,rfl,Nat.zero_le _,(not_le.mp r).le,(cross_iff A ratio ne).mp q⟩
    rw [if_neg q]
    have before : loss A < η*d/10 := not_le.mp ((cross_iff A ratio ne).not.mp q)
    by_cases u : p^(W*l) ≤ (rows A L).card
    · rw [if_pos u]
      exact ⟨[],.spectral,rfl,Nat.zero_le _,u,row_price A L full prime margin ne before.le⟩
    rw [if_neg u]
    cases gas with
    | zero => rw [pow_zero,one_mul] at enough; exact (before.not_ge enough).elim
    | succ k =>
      obtain ⟨z,e⟩ := exists_shift A L full ne xs all
      obtain ⟨ne',r,j,f⟩ := growing A L full w prime v ne big (not_le.mp u) e
      have one : (1:ℝ) ≤ W := by exact_mod_cast w
      have start' : Seed (cut A z) p a b W (l+1) := by
        refine ⟨ne',r,fun t => ?_⟩
        exact (early _ ratio ne' ambient (by linarith) (by linarith) t).elim
      have enough' : η*d/10 ≤ (3/2:ℝ)^k * loss (cut A z) := by
        rw [pow_succ,mul_assoc] at enough
        exact enough.trans (mul_le_mul_of_nonneg_left j (by positivity))
      obtain ⟨path,flag,rec',ok⟩ := ih k (Nat.lt_succ_self _) _ (by omega : 1 ≤ l+1) start' enough'
      exact ⟨z::path,flag,by simp [e,rec'],continued A L ok⟩

end QIso.Thinning

