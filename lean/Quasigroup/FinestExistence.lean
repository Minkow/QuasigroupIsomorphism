import Quasigroup.FinestSplice

/-! Induct on the prime-field dimension. Both smaller representations are equipped with their genuine induced actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable [FiniteDimensional (ZMod p) V]

namespace Series

theorem of_dimension (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
      [FiniteDimensional (ZMod p) V], finrank (ZMod p) V ≤ d → Nonempty (Series p G V) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro X a s f q small
    rcases subsingleton_or_nontrivial X with z|n
    · exact ⟨empty G p X⟩
    by_cases irr : ¬ Reducible (⊤ : Subgroup G) p X
    · exact ⟨single irr⟩
    obtain ⟨D,k,ne,h⟩ := not_not.mp irr
    have v : InvariantUnder G D.toAddSubgroup := fun g => k ⟨g,mem_top _⟩
    have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr ne)
    rw [finrank_bot] at pos
    have b := D.finrank_quotient_add_finrank
    letI := sub v
    letI := quot v
    obtain ⟨S⟩ := ih _ (lt_of_lt_of_le (Submodule.finrank_lt h) small) (↥D) le_rfl
    obtain ⟨T⟩ := ih (finrank (ZMod p) (X ⧸ D)) (by omega) (X ⧸ D) le_rfl
    exact ⟨splice v S T⟩

def choose (p : ℕ) [Fact p.Prime] (G V : Type u) [Group G] [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction G V] [FiniteDimensional (ZMod p) V] :
    Series p G V :=
  Classical.choice (of_dimension G p _ V le_rfl)

end Series

end QIso.Finest

