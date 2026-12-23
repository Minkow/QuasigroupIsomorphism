import Quasigroup.CoverLoss

/-! Only local class and prime information is needed upstairs.
No lifts have to be supplied when constructing the chain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

abbrev stage := (Nat.card (square π z)).log2

theorem perfect_above (i : ι) : Perfect (above π z (stage π z) i) :=
  stable (axis (up π z) i) ((Nat.card_le_card_of_injective _
    Subtype.val_injective).trans_lt Nat.lt_log2_self)

structure Local (A : Finset ℕ) (c : ι → ℕ) : Prop where
  full : Function.Surjective π
  covers : ∀ i, Function.Surjective (z i)
  perfect : ∀ i, Perfect (⊤ : Subgroup (W i))
  tiny : ∀ i, Nat.card (z i).ker ≤ 2
  two : 2 ∈ A
  primes : ∀ i, ∃ p ∈ A, Nat.Prime p ∧ IsPGroup p (inside π z (stage π z) i)
  bound : ∀ i, ClassLE (inside π z (stage π z) i) (c i)

namespace Local
variable {π z} {A : Finset ℕ} {c : ι → ℕ} (h : Local π z A c)
include h

omit [Finite G] [Fintype ι] in
theorem basic :
    Bounds π (image π z (stage π z)) (part π z (stage π z)) c where
  toSlices := slices π z h.full h.covers h.perfect _
  stable i := (inferInstance : (inside π z (stage π z) i).Normal).map _ (back_sur π z h.covers)
  lower := lower π z _
  classes i := mapped _ (h.bound i)
  small i := by
    letI := (inferInstance : (inside π z (stage π z) i).Normal).map _ (back_sur π z h.covers)
    exact (lost (components (up_sur π z h.full) h.perfect _)).trans (h.tiny i)

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem natural (i : ι) : Perfect (⊤ : Subgroup (C i)) := by
  have k := (h.perfect i).image (z i)
  rwa [Subgroup.map_top_of_surjective _ (h.covers i)] at k

variable [IsSolvable π.ker] {b t : ℕ}

theorem product (room : Nat.card G < 2^(b+1)) :
    Finset.univ.sup (image π z (stage π z)) = finalPart G b :=
  h.basic.toSlices.exact (fun i => (perfect_above π z i).image (back π z)) room

theorem endpoint (room : Nat.card G < 2^(b+1)) (sum : ∑ i, c i < 2^t) :
    Endpoint π b (t+1) A := by
  apply h.basic.endpoint (perfect_pi h.natural) h.two _ room sum
  intro i
  obtain ⟨p,m,q,w⟩ := h.primes i
  exact ⟨p,m,q,w.map _⟩

end Local

end Cover
end QIso.Separation
