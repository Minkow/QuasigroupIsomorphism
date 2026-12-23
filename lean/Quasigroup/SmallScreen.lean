import Quasigroup.CubicTest
import Quasigroup.CrossSmall

/-! Uniform arithmetic hypotheses for small abelian coefficient
groups. Only the logarithm of their order needs to be bounded. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Planes.PlanarSL
universe u v w z
variable {G : Type u} [Group G] {H W : Type v} [Group H] [Group W]
    {K : Type z} [Field K] {J : Type w} [Fintype J] [DecidableEq J]
    {p b q l : ℕ} [Fact p.Prime] {s : Fin 3 → G}

def Screen (s : Fin 3 → G) (p b : ℕ) : Prop :=
  ∀ {M : Type v} [AddCommGroup M] [Finite M] {d : ℕ},
    Nat.card M = p^d → Nat.card M ≤ 2^b →
      ∀ ρ : Rep G M, word ρ s [0,1,2] = 0

theorem Screen.same [CharP K p] (f : H →* G) (π : H →* W) (sur : Function.Surjective π)
    (pg : IsPGroup p π.ker) (F : (Fin 3 → SL K J) →* W) {a j k : J}
    (x : a ≠ j) (y : k ≠ a) (z : k ≠ j) (space : 2*b < Fintype.card J ^ 3)
    (t : Fin 3 → H) (comm : ∀ i j, Commute (t i) (t j))
    (cop : q.Coprime p) (per : ∀ i, t i ^ q = 1)
    (pos : ∀ i, π (t i) = F (letters K p a i)) (lift : ∀ i, s i = f (t i)) :
    Screen.{u,v} s p b := by
  intro M _ _ d order bound ρ
  have le : d ≤ b := by
    rw [order] at bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans bound)
  rw [show s = f ∘ t from funext lift]
  change word (ρ.comp f) t [0,1,2] = 0
  rw [←product_word]
  exact (fixed_small x y z ((Nat.mul_le_mul_left _ le).trans_lt space) F sur pg
    comm cop per pos order (ρ.comp f)).1

theorem Screen.other [Finite H] [Fact l.Prime] [CharP K l]
    (f : H →* G) (π : H →* W) (sur : Function.Surjective π)
    (pg : IsPGroup l π.ker) (F : Matrix.SpecialLinearGroup J K →* W)
    (gen : GeneratesNormally F) (ne : p ≠ l) (room : 3 ≤ Fintype.card J)
    (bound : b^8 < 2^(Fintype.card J-2))
    (h : H) (avoid : l.Coprime q) (per : h^q = 1) (lift : s 0 = f h) :
    Screen.{u,v} s p b := by
  intro M _ _ d order size ρ
  have cop : l.Coprime (Nat.card M) := by
    rw [order]
    exact ((Nat.coprime_primes Fact.out Fact.out).mpr ne.symm).pow_right _
  have e : act ρ (f h) = 1 := fixes_small gen room π sur pg size bound cop (ρ.comp f) avoid per
  rw [word_cons,lift,e,sub_self,zero_mul]

end QIso.Cross
