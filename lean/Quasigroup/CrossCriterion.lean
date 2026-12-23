import Quasigroup.CrossLifts
import Quasigroup.CrossPerm
import Quasigroup.CrossNine

/-! A single family of nine tests works simultaneously on all
modules. Supply a normally generating special linear image in the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

variable {s : Fin 9 → SpecialLinearGroup N K} {B : Fin 9 → Set N}
variable {W : Type u} [Group W] [CharP K p] {f : SpecialLinearGroup N K →* W}

def Criterion (t : Fin 9 → G) (l : ℕ) : Prop :=
  (∀ i j, Commute (t i) (t j)) ∧
  (∀ v : Fin 3 → Fin 9, Nat.card (closure (Set.range (t ∘ v))) ≤ 125) ∧
  (∀ {M : Type u} [AddCommGroup M], (∀ x : M, l • x = 0) →
    ∀ ρ : Rep G M, Triple ρ t → ρ.ker = ⊤)

variable [Finite G] [Fact p.Prime] (π : G →* W) (sur : Function.Surjective π)
    (pg : IsPGroup p π.ker) (pf : Perfect (⊤ : Subgroup G)) (gen : GeneratesNormally f)
    (prime : l.Prime) (ne : l ≠ p)
include sur pg pf gen prime ne

theorem criterion [Finite W] (room : 46 ≤ Fintype.card N) :
    ∃ t : Fin 9 → G, Criterion t l := by
  haveI := pg.isNilpotent
  obtain ⟨q,k,r,c,_,⟨D⟩⟩ := choose_cycle (Fact.out : p.Prime) prime
  obtain ⟨s,B,o,Y,per⟩ := SmallCycle.nine K room D
  have comm (i j) : Commute ((f ∘ s) i) ((f ∘ s) j) := (Y.pairwise i j).map f
  obtain ⟨d⟩ := lift_family π sur pg comm c (fun i => by
    rw [Function.comp_apply,←map_pow,per,map_one])
  refine ⟨d.t,d.commute,d.small r.pos k,?_⟩
  intro M _ tor ρ h
  exact cross_triple Y gen ((Nat.coprime_primes Fact.out prime).mpr ne.symm) π sur pf
    d.t d.change d.commute tor ρ h

theorem small_or_triple [Finite W] (room : 46 ≤ Fintype.card N) :
    ∃ t : Fin 9 → G, Criterion t l ∧
      ∀ {M : Type u} [AddCommGroup M] [Finite M], (∀ x : M, l • x = 0) →
        ∀ ρ : Rep G M, (∃ a : ℕ, Nat.card M ≤ 2^a ∧ a^8 < 2^(Fintype.card N-2)) ∨
          Triple ρ t → ρ.ker = ⊤ := by
  obtain ⟨t,h⟩ := criterion π sur pg pf gen prime ne room
  refine ⟨t,h,?_⟩
  intro M _ _ tor ρ test
  rcases test with ⟨a,size,z⟩|e
  · haveI := pg.isNilpotent
    exact Gap.kernel sur ((Nat.coprime_primes Fact.out prime).mpr ne.symm) (fourth_gap f gen z) pf ⟨tor,size⟩ ρ
  exact h.2.2 tor ρ e

omit [Finite G] [Fact p.Prime] sur pg pf gen prime ne in
theorem Criterion.module {t : Fin 9 → G} (d : Criterion t l) (F : Type*)
    [Field F] [CharP F l] [Module F M] (ρ : Rep G M) (e : Triple ρ t) : ρ.ker = ⊤ :=
  d.2.2 (fun x => by rw [←Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F l,zero_smul]) ρ e

end QIso.Cross
