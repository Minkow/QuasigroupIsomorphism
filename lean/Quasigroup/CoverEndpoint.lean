import Quasigroup.CoverInput

/-! Structural form of separation for a product of factors. Only
orders of the original group and natural matrix ranks appear in the tests. -/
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

open Corners

structure Data (A : Finset ℕ) (p : ι → ℕ) (a b : ℕ) : Prop where
  full : Function.Surjective π
  covers : ∀ i, Function.Surjective (z i)
  tiny : ∀ i, Nat.card (z i).ker ≤ 2
  two : 2 ∈ A
  primes : ∀ i, p i ∈ A ∧ Nat.Prime (p i)
  mass : Nat.card G ≤ 2^a
  factors : ∀ i, Nonempty (Factor (W i) (p i) a b)

namespace Data
variable {π z} {A : Finset ℕ} {p : ι → ℕ} {a b : ℕ} (d : Data π z A p a b)
include d

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem perfect (i : ι) : Perfect (⊤ : Subgroup (W i)) :=
  (Classical.choice (d.factors i)).perfect

variable [IsSolvable π.ker]

theorem radical_bound (i : ι) :
    IsPGroup (p i) (radical π z i) ∧ ClassLE (radical π z i) (classCap b) := by
  let r := Classical.choice (d.factors i)
  haveI := local_soluble π z d.full d.perfect i
  have h := r.give (d.primes i).2 (local_perfect π z i) (localMap π z i)
    (local_sur π z d.full d.perfect i) ((local_size π z d.full d.perfect i).trans d.mass)
  exact ⟨return_prime π z d.full d.perfect i h.1,return_class π z d.full d.perfect i h.2⟩

theorem localInputs : Local π z A (fun _ => classCap b) :=
  ⟨d.full,d.covers,d.perfect,d.tiny,d.two,
    fun i => ⟨p i,(d.primes i).1,(d.primes i).2,(d.radical_bound i).1⟩,
    fun i => (d.radical_bound i).2⟩

theorem endpoint {k : ℕ} (room : Nat.card G < 2^(k+1)) :
    Endpoint π k (Local.lengthCap (Fintype.card ι * classCap b)) A := by
  apply d.localInputs.endpoint room (t := (Fintype.card ι * classCap b).log2+1)
  simpa using Nat.lt_log2_self (n := Fintype.card ι * classCap b)

end Data

end Cover
end QIso.Separation
