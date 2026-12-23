import Quasigroup.SliceLiftSilence

/-! A diagonal word is legal for the eight-row shift relations. It detects a coprime-period element on every additive module of prime exponent. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Separation Cross Subgroup
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1120000
def diagonal (g : G) : Fin 3 → G := fun _ => g

theorem cube {M : Type u} [AddCommGroup M] (ρ : Rep G M) (x : G) :
    word ρ (diagonal x) [0,1,2] = (act ρ x - 1)^3 := by
  rw [word_cons,word_cons,word_cons,word_nil,mul_one,←mul_assoc,pow_succ,pow_two]
  rfl

omit [Fact p.Prime] in
theorem repeat_kill {M : Type u} [AddCommGroup M] (ρ : Rep G M) (x : G) {q : ℕ}
    (per : x^q = 1) (cop : q.Coprime p) (tor : ∀ y : M, p • y = 0)
    (test : word ρ (diagonal x) [0,1,2] = 0) : x ∈ ρ.ker := by
  rw [cube] at test
  apply (act_iff _ _).mp
  by_contra nz
  exact persists cop (end_tor tor) (by rw [←map_pow,per,map_one]) nz 2 test

structure Probe (f : H →* G) (p a : ℕ) where
  x : H
  valid : Screen.{u,u} (diagonal (f x)) p a
  forces : ∀ {M : Type u} [AddCommGroup M], (∀ y : M, p • y = 0) →
    ∀ ρ : Rep G M, word ρ (diagonal (f x)) [0,1,2] = 0 → (ρ.comp f).ker = ⊤

end QIso.SliceLift

