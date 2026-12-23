import Quasigroup.NumberFinal

/-! Discard incompatible target cardinalities before forming any tuple. Prefixes may include spurious branches. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]
variable {xs : List X} {ks : List (ZMod p)}
variable {I : Type i} (P : Finset I) (D : I → Finset (U →+ V))

def retained (m : ℕ) := P.filter (fun i => (D i).card = m)

def shortImages (m : ℕ) (c : Fin n → ZMod p) (R : ℕ) :=
  (retained P D m).biUnion fun i => store (D i) c R

def longImages (p : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) V] (m n : ℕ) :=
  (retained P D m).biUnion fun i => candidates (ZMod p) (D i) n

omit [Fintype U] [Fintype X] [DecidableEq Y] [DecidableEq V] in
theorem retained_count (m : ℕ) : (retained P D m).card ≤ P.card := card_filter_le _ _

omit [Fintype X] [DecidableEq Y] in
theorem short_count (m R : ℕ) (c : Fin n → ZMod p) :
    (shortImages P D m c R).card ≤ P.card*(m^n*R) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (retained_count P D m))
  apply card_biUnion_le_card_mul
  intro i h
  exact (store_bound _ _ _).trans_eq (by rw [(mem_filter.mp h).2])

omit [Fintype X] [DecidableEq Y] in
theorem long_count (m n : ℕ) :
    (longImages P D p m n).card ≤ P.card*(Fintype.card U*m^n) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (retained_count P D m))
  apply card_biUnion_le_card_mul
  intro i h
  exact (amount _ _).trans_eq (by rw [(mem_filter.mp h).2])

omit [Fintype U] [DecidableEq V] in
theorem cardinal (z : Corresponds a b A S) : S.card = A.toFinset.card := by
  apply card_equiv (act a b).toEquiv.symm
  intro M
  obtain ⟨L,rfl⟩ := (act a b).surjective M
  change _ ↔ (act a b).symm (act a b L) ∈ A.toFinset
  rw [AddEquiv.symm_apply_apply,List.mem_toFinset,z L]

omit [Fintype U] [DecidableEq V] in
theorem kept {k : I} (e : k ∈ P) (z : Corresponds a b A (D k)) :
    k ∈ retained P D A.toFinset.card := mem_filter.mpr ⟨e,cardinal a b z⟩

end QIso.Numbering

