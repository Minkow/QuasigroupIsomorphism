import Quasigroup.PerfectResidue
import Quasigroup.PrimeCap
import Mathlib.GroupTheory.PGroup

/-! Control the primes of the actual discarded kernel, including
overlaps between different normal subgroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {ι : Type w} {C : ι → Type v} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {P : ι → Subgroup G}

variable {A : Finset ℕ}

theorem card_along (e : H ≤ K) : Nat.card H * H.relIndex K = Nat.card K := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ H K bot_le e

theorem join_card (H K : Subgroup G) [H.Normal] :
    Nat.card ↥(H ⊔ K) ∣ Nat.card H * Nat.card K := by
  have e := card_along (le_sup_left : H ≤ H ⊔ K)
  rw [relIndex_sup_left] at e
  rw [←e]
  exact Nat.mul_dvd_mul_left _ (H.relIndex_dvd_card K)

variable [Finite G]

theorem supported (norm : ∀ i, (P i).Normal) (local_primes : ∀ i, (Nat.card (P i)).primeFactors ⊆ A)
    (s : Finset ι) : (Nat.card ↥(s.sup P)).primeFactors ⊆ A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    haveI := norm i
    have nz : Nat.card (P i) * Nat.card ↥(s.sup P) ≠ 0 :=
      (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'
    rw [Finset.sup_insert]
    refine (Nat.primeFactors_mono (join_card _ _) nz).trans ?_
    rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne']
    exact Finset.union_subset (local_primes i) ih

theorem plus_two [H.Normal] (e : H ≤ K)
    (small : Nat.card (K.map (QuotientGroup.mk' H)) ≤ 2)
    (two : 2 ∈ A) (old : (Nat.card H).primeFactors ⊆ A) :
    (Nat.card K).primeFactors ⊆ A := by
  rw [←relIndex_ker,QuotientGroup.ker_mk'] at small
  intro p m
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp m
  rw [←card_along e] at dvd
  rcases pr.dvd_mul.mp dvd with t|t
  · exact old (Nat.mem_primeFactors.mpr ⟨pr,t,Nat.card_pos.ne'⟩)
  have pos : 0 < H.relIndex K := Nat.pos_of_dvd_of_pos (H.relIndex_dvd_card K) Nat.card_pos
  have eq := le_antisymm ((Nat.le_of_dvd pos t).trans small) pr.two_le
  exact eq.symm ▸ two

namespace Bounds
variable {U : ι → Subgroup G} {c : ι → ℕ} (b : Bounds π P U c) [Fintype ι]
include b

theorem primes (two : 2 ∈ A) (small : ∀ i, (Nat.card (U i)).primeFactors ⊆ A) :
    (Nat.card ↥(Finset.univ.sup P ⊓ π.ker)).primeFactors ⊆ A := by
  rw [b.split]
  apply supported
  · intro i
    haveI := b.normal i
    infer_instance
  intro i
  haveI := b.stable i
  exact plus_two (b.lower i) (b.small i) two (small i)

end Bounds

theorem p_part {p : ℕ} (h : Nat.Prime p) (m : p ∈ A) (q : IsPGroup p H) :
    (Nat.card H).primeFactors ⊆ A := by
  haveI : Fact p.Prime := ⟨h⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp q
  intro r t
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp t
  rw [e] at dvd
  rwa [(Nat.prime_dvd_prime_iff_eq pr h).mp (pr.dvd_of_dvd_pow dvd)]

end QIso.Separation
