import Quasigroup.KernelPrimes
import Quasigroup.DerivedBuild

/-! Turn local structural bounds into a specification for the
stable derived subgroup. Neither the local preimages nor their
normal subgroups are needed as lists of elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {C : Type v} [Group C] {π : G →* C} {b t : ℕ} {A : Finset ℕ}
abbrev finalPart (G : Type u) [Group G] (b : ℕ) := derived (⊤ : Subgroup G) b
abbrev removed (π : G →* C) (b : ℕ) := finalPart G b ⊓ π.ker

structure Endpoint (π : G →* C) (b t : ℕ) (A : Finset ℕ) : Prop where
  full : (finalPart G b).map π = ⊤
  stops : derived (removed π b) t = ⊥
  primes : (Nat.card ↥(removed π b)).primeFactors ⊆ A

theorem restrict [Finite G] [IsSolvable π.ker] [H.Normal]
    (perfect : Perfect (⊤ : Subgroup C)) (sur : H.map π = ⊤)
    (cut : derived (H ⊓ π.ker) t = ⊥)
    (prime : (Nat.card ↥(H ⊓ π.ker)).primeFactors ⊆ A) (room : Nat.card G < 2^(b+1)) :
    Endpoint π b t A := by
  have le : removed π b ≤ H ⊓ π.ker := inf_le_inf (residue_le π sur room) le_rfl
  have onto' : Function.Surjective π := fun x => by
    have q : x ∈ H.map π := by rw [sur]; exact mem_top _
    obtain ⟨g,_,e⟩ := q
    exact ⟨g,e⟩
  exact ⟨residue_full π onto' perfect b,
    bot_unique ((derived_mono le t).trans_eq cut),
    (Nat.primeFactors_mono (card_dvd_of_le le) Nat.card_pos.ne').trans prime⟩

namespace Bounds
variable {ι : Type w} [Fintype ι] {Q : ι → Type v} [∀ i, Group (Q i)]
    {π : G →* ∀ i, Q i} {P U : ι → Subgroup G} {c : ι → ℕ} (s : Bounds π P U c)
include s

theorem endpoint [Finite G] [IsSolvable π.ker] (perfect : Perfect (⊤ : Subgroup (∀ i, Q i)))
    (two : 2 ∈ A) (pr : ∀ i, ∃ p ∈ A, Nat.Prime p ∧ IsPGroup p (U i))
    (room : Nat.card G < 2^(b+1)) (long : ∑ i, c i < 2^t) :
    Endpoint π b (t+1) A := by
  haveI := s.join_normal Finset.univ
  refine Separation.restrict perfect s.full (s.last long) (s.primes two ?_) room
  intro i
  obtain ⟨p,m,h,k⟩ := pr i
  exact p_part h m k

end Bounds

end QIso.Separation
