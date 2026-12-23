import Quasigroup.DetectorBudget
import Quasigroup.FibreTrailResidual

/-! Count the actual ternary positions, keeping the detector parameter separate from the row arity. At cutoff z squared plus four, the power of z for scalar positions drops from ten to eight. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

open RowCost Active
variable {n l z p : ℕ} [Fact p.Prime]
    {M : V.Names → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)]
    [∀ i, Module (ZMod p) (M i)] (B : V.Equations 3 (ZMod p) M)
    (size : Fintype.card α ≤ n) (big : 2 ≤ n) (hz : 1 ≤ z)
    (small : l ≤ z^6) (cap : ∀ i, Nat.card (M i) ≤ n^l)

include size big in
theorem triples (V : Family P) : Nat.card (V.Strip 3) ≤ n^6 := by
  refine (V.lines 3).trans ?_
  rw [show 6 = 2*3 by decide,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.add_le_add_right size 1).trans (n_one big)) _

include size big hz small in
theorem count (V : Family P) :
    (Nat.card (V.Strip 3)*n^(l*3)+1)^listExp z ≤ n^(480*z^8) := by
  have u := Nat.one_le_pow 6 z hz
  have e : Nat.card (V.Strip 3)*n^(l*3) ≤ n^(9*z^6) := by
    refine (Nat.mul_le_mul_right _ (triples size big V)).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have w : 1 ≤ n^(9*z^6) := Nat.one_le_pow _ _ (by omega)
  have f : Nat.card (V.Strip 3)*n^(l*3)+1 ≤ n^(10*z^6) := by
    apply le_trans (b := n^(9*z^6+1))
    · rw [pow_succ]
      nlinarith
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have t : listExp z ≤ 48*z^2 := by
    have := arity hz
    have := Nat.one_le_pow 2 z hz
    unfold listExp
    omega
  refine (Nat.pow_le_pow_left f _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left _ t).trans_eq (by ring))

include size big hz small cap in
theorem positions (hp : p ≤ n^l) (U : Finset V.Names) :
    Nat.card (Laws.Window B U (limit z)) ≤ n^(481*z^8) := by
  have pos : 0 < n := by omega
  rw [Laws.positions]
  have list : (listed B.boundary (limit z) U).ncard ≤ n^(480*z^8) := by
    letI : ∀ j, Finite (B.D j) := fun j => Finite.of_surjective _ (B.legal j).mkQ_surjective
    haveI := Finite.of_equiv _ (dualEquiv (ZMod p) (Space B.D)).toEquiv
    refine (Set.ncard_le_ncard (t := sparse (ZMod p) B.D (listExp z))
      (fun _ h => h.1)).trans ?_
    exact (sparse_size _ (fun j => B.quotient_size j j.property.2 pos cap) _).trans
      (count size big hz small V)
  refine (Nat.mul_le_mul list hp).trans ?_
  rw [←pow_add]
  have := small.trans (Nat.pow_le_pow_right hz (by decide : 6 ≤ 8))
  exact Nat.pow_le_pow_right pos (by omega)

end QIso.FibreTrail

