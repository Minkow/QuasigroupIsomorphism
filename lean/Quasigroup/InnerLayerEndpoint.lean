import Quasigroup.InnerLayerCoordinates
import Quasigroup.InnerLayerJoin
import Quasigroup.SeparationRoute

/-! A short abelian series inside the actual input group. The prime list may contain all primes of the original kernel. Its cardinality will be bounded by the bit length of the original group order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000

variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {P : ι → Subgroup G} {f : G →* ∀ i, C i}
    {c : ι → ℕ} {t k : ℕ} {A : Finset ℕ}


open Corners
variable [Finite G] [Fintype ι] [IsSolvable f.ker]
variable (sur : Function.Surjective f) (natural : ∀ i, Perfect (⊤ : Subgroup (C i)))
    (mass : Nat.card f.ker ≤ 2^a)
    (tests : ∀ i, ∃ p, p.Prime ∧ Tests (C i) p a b)
include sur natural mass tests

omit [Fintype ι] in
theorem local_classes (room : Nat.card G < 2^(k+1)) (i : ι) :
    ∃ p, p.Prime ∧ IsPGroup p (pieces (component f k) f.ker i) ∧
      ClassLE (pieces (component f k) f.ker i) (classCap b) := by
  obtain ⟨p,h,d⟩ := tests i
  haveI : Fact p.Prime := ⟨h⟩
  have pf : Perfect (component f k i) := stable (axis f i)
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt room)
  exact ⟨p,h,estimate (components sur natural k) i d pf mass⟩

theorem endpoint (room : Nat.card G < 2^(k+1))
    (pr : (Nat.card f.ker).primeFactors ⊆ A) :
    Endpoint f k (Cover.Local.lengthCap (Fintype.card ι * classCap b)) A := by
  refine ⟨residue_full f sur (perfect_pi natural) k,?_,
    (Nat.primeFactors_mono (card_dvd_of_le (show removed f k ≤ f.ker from inf_le_right))
      Nat.card_pos.ne').trans pr⟩
  unfold removed
  rw [← product_equals sur natural room]
  have h := local_classes sur natural mass tests room
  have j : ∀ i, ClassLE (pieces (component f k) f.ker i) (classCap b) := by
    intro i
    obtain ⟨_,_,_,q⟩ := h i
    exact q
  apply stops (c := fun _ => classCap b) (components sur natural k).normal _ j
  · simpa using (Nat.lt_log2_self (n := Fintype.card ι * classCap b))
  exact fun i => stable (axis f i)
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt room)

end QIso.Separation.InnerLayer

