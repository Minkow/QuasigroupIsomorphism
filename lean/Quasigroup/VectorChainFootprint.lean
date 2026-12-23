import Quasigroup.VectorChainTasks

/-! The bound uses the prime support of the ambient group only as an upper bound. The traversal reads smaller primes from the computed kernel. Digit counts are per complete return, summed over all layers. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}
variable (h : Ready Z b r p) (A : Stage G)

noncomputable def footprint (G : Type u) (m p : ℕ) (s : ℕ) :=
  (1+s+(Nat.card G).primeFactors.card*m)^p

omit [DecidableEq Y] [Finite Y] in
theorem within {J : Subgroup G} :
    (Nat.card J).primeFactors.card ≤ (Nat.card G).primeFactors.card :=
  Finset.card_le_card (Nat.primeFactors_mono J.card_subgroup_dvd_card Nat.card_pos.ne')

include sz base h in
theorem budget (g : G) :
    (atRep A Z.cut.J g).board.weight ((spectrum U m Z.files.rows).card*m) ^
      (9^Z.files.rows.length) ≤ footprint G m p A.board.degree := by
  have c := (spectrum_le sz (cutBase base Z.cut.J) Z.files.rows).trans (within (J := Z.cut.J))
  have u : (atRep A Z.cut.J g).board.degree = A.board.degree := rfl
  rw [Board.weight,u,footprint]
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _) _).trans
    (Nat.pow_le_pow_right (by omega) h.factor)

theorem size (g : G) :
    (branchAt sz base pos h A g).last.board.degree ≤ footprint G m p A.board.degree := by
  let F := branchAt sz base pos h A g
  have q := F.route.size.trans (budget sz base h A g)
  exact le_trans (show F.route.last.degree ≤ F.route.last.weight _ by
    unfold Board.weight; omega) q

include h sz base pos in
theorem digits_bound (mass : Nat.card G ≤ 2^b) :
    (∑ i ∈ Finset.range Z.files.rows.length,
      LayerModuli.bill (spectrum U m Z.files.rows) m (sectionSize U m Z.files.rows i)) ≤ b := by
  have w := total h.valid sz (cutBase base Z.cut.J) pos
  have v : Nat.card (kernel Z b) ≤ 2^b :=
    (Nat.card_le_card_of_injective _ (kernel Z b).subtype_injective).trans
      ((Nat.card_le_card_of_injective _ Z.cut.J.subtype_injective).trans mass)
  have a := Nat.log_mono_right (b := 2) v
  rw [Nat.log_pow (by decide)] at a
  exact w.trans a

end QIso.VectorChain

