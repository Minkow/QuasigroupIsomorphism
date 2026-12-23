import Quasigroup.CrossResidue
import Quasigroup.CrossNormal

/-! Cross-characteristic small modules at a fixed index. Direct
control over the entire abelian group avoids the power filtration. -/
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

omit [CharP K p] in
theorem normal_image_perfect (gen : GeneratesNormally f) (room : 3 ≤ Fintype.card N) :
    Perfect (⊤ : Subgroup W) := by
  let H := ⁅(⊤ : Subgroup W),(⊤ : Subgroup W)⁆
  apply gen H inferInstance
  obtain ⟨a⟩ : Nonempty (Fin 3 ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have d : a 0 ≠ a 1 := a.injective.ne (by decide)
  have e : a 0 ≠ a 2 := a.injective.ne (by decide)
  have t : a 2 ≠ a 1 := a.injective.ne (by decide)
  have h : move K d 1 ∈ H.comap f := by
    rw [mem_comap,←mul_one (1 : K),←across d e t,map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have full := normal_move d e t h
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ H.comap f by rw [full]; trivial)

variable [Finite G] [Fact p.Prime] [Finite M] {q r : ℕ}

theorem Gap.prime_to (gap : Gap W p (a^4)) (perf : Perfect (⊤ : Subgroup W))
    (π : G →* W) (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (size : Nat.card M ≤ 2^a) (cop : Nat.Coprime p (Nat.card M)) (ρ : Rep G M)
    (avoid : Nat.Coprime p q) (per : x ^ q = 1) : x ∈ ρ.ker := by
  obtain ⟨H,pf,onto,keep⟩ := perfect_core sur pg perf
  haveI := (prime_restrict pg H).isNilpotent
  have k := Gap.kernel onto cop gap pf ⟨fun _ => card_nsmul_eq_zero',size⟩
    (ρ.restrict H)
  exact (show (⟨x,keep avoid per⟩ : H) ∈ (ρ.restrict H).ker by rw [k]; trivial)

theorem fixes_small (gen : GeneratesNormally f) (room : 3 ≤ Fintype.card N)
    (π : G →* W) (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (size : Nat.card M ≤ 2^a) (threshold : a^8 < 2^(Fintype.card N-2))
    (cop : Nat.Coprime p (Nat.card M)) (ρ : Rep G M)
    (avoid : Nat.Coprime p q) (per : x ^ q = 1) : act ρ x = 1 :=
  (act_iff _ _).mpr (Gap.prime_to (fourth_gap f gen threshold)
    (normal_image_perfect gen room) π sur pg size cop ρ avoid per)

theorem fixed_index (gen : GeneratesNormally f) (room : 3 ≤ Fintype.card N)
    (π : G →* W) (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (prime : l.Prime) (ne : l ≠ p) (order : Nat.card M = l^r)
    (threshold : (r*l.log2.succ)^8 < 2^(Fintype.card N-2))
    (ρ : Rep G M) (avoid : Nat.Coprime p q) (per : x ^ q = 1) : act ρ x = 1 := by
  have c : p.Coprime (Nat.card M) := by
    rw [order]
    exact ((Nat.coprime_primes Fact.out prime).mpr ne.symm).pow_right _
  apply fixes_small gen room π sur pg _ threshold c ρ avoid per
  rw [order,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self.le _

end QIso.Cross
