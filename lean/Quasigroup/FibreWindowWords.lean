import Quasigroup.FibreWindowSearch
import Quasigroup.FibreWindowScale

/-! Count the words generated before filtering or deduplication. Counting just the valid distinct functionals would leave open the cost of producing them. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing FibreScale KnownBoard Clifford PrimeCuts
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
include w

open Geometry.Prefix Finset Module
variable {J : Type u} [Fintype J] {D : J → Type u} [∀ j, AddCommGroup (D j)]
    [∀ j, Finite (D j)] {p : ℕ} [Fact p.Prime] [∀ j, Module (ZMod p) (D j)]

def words (p : ℕ) [Fact p.Prime] (D : J → Type u) [∀ j, AddCommGroup (D j)]
    [∀ j, Module (ZMod p) (D j)] [∀ j, Finite (D j)] (d : ℕ) :=
  letI := alphabet p D
  lists (univ : Finset (Entry (ZMod p) D)) (8*(1+d))

omit w in
theorem words_bound (h : ∀ j, Nat.card (D j) ≤ n) (d : ℕ) :
    (words p D d).card ≤ (Nat.card J * n + 1)^(8*(1+d)) := by
  letI := alphabet p D
  letI : ∀ j, Finite (Dual (ZMod p) (D j)) := fun j => Finite.of_equiv _
    (dualEquiv (ZMod p) (D j)).toEquiv
  rw [words]
  refine (lists_bound _ _).trans ?_
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [card_univ,← Nat.card_eq_fintype_card,Entry,Nat.card_sigma,
    Nat.card_eq_fintype_card (α := J)]
  have e := sum_le_card_nsmul univ (fun j => Nat.card (Dual (ZMod p) (D j))) n
    (fun j _ => (dual_card _ _).trans_le (h j))
  simpa only [card_univ,smul_eq_mul] using e

open Family RowCost
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {z : ℕ}
    {E : V.Names → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    [∀ i, Finite (E i)] (L : V.Equations 3 (ZMod p) E)

omit w in
theorem ternary (size : Fintype.card α ≤ n) (big : 2 ≤ n) (hz : 1 ≤ z)
    (small : k ≤ z^6) (cap : ∀ i, Nat.card (E i) ≤ n^k) :
    letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
    (words p L.D (limit z)).card ≤ n^(480*z^8) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  exact (words_bound (p := p)
    (fun j => L.quotient_size j j.property.2 (by omega : 0 < n) cap) _).trans
      (FibreTrail.count size big hz small V)

end QIso.FibreWindow

