import Quasigroup.ResidualScanCriterion
import Quasigroup.FlagScanDeck

/-! At most b times the number of points many evaluations of the action after one derived scan. Predicate evaluation requires neither an enumeration of the image nor an equality test on permutations. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C] (π : G →* C)
    {b : ℕ} {S T : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
set_option maxHeartbeats 650000

def list (member : G → List G → Bool) (S : List G) (b : ℕ) :=
  select member (NormalList.fast member S b)

variable {X : Type w} (τ : G →* Equiv.Perm X) (B : FlagScan.Deck X)

def detects (T : List G) :=
  letI := B.dec
  T.all fun g => B.entries.all fun x => decide (τ g x = x)

variable [Finite G] (mass : Nat.card G ≤ 2^b) (gen : groupOf S = ⊤)
include mass
include gen ok in
theorem generates : groupOf (list member S b) = finalPart G b := by
  rw [list,Short.generates ok]
  exact NormalList.fast_correct ok
    (mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))) gen

include ok in
theorem length (S : List G) : (list member S b).length ≤ b :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((short ok _).trans ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans mass))

theorem verified (v : groupOf T = finalPart G b) :
    detects τ B T = true ↔ IsSolvable τ.range := by
  letI := B.dec
  simp only [detects,List.all_eq_true,decide_eq_true_eq,by_list τ mass v]
  exact ⟨fun h g m => Equiv.ext fun x => h g m x (B.all x),
    fun h g m x _ => by rw [h g m];rfl⟩

include ok gen in
theorem scanned :
    detects τ B (list member S b) = true ↔ IsSolvable τ.range :=
  verified τ B mass (generates ok mass gen)

end QIso.ResidualScan

