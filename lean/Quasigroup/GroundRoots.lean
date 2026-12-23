import Quasigroup.ModularPower

/-! Remove repeated roots and factors without a ground-field root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]

variable [Finite K]
def ground (K : Type u) [Field K] [Finite K] := (X : K[X]) ^ Nat.card K - X

theorem nonzero (K : Type u) [Field K] [Finite K] : ground K ≠ 0 :=
  FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card

theorem split_ground : Splits (RingHom.id K) (ground K) := by
  letI := Fintype.ofFinite K
  rw [splits_iff_card_roots,ground,Nat.card_eq_fintype_card,FiniteField.roots_X_pow_card_sub_X,
    ← Finset.card_def,Finset.card_univ,FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]

def inside (f : K[X]) := f ∣ ground K

theorem inside.ne {f : K[X]} (h : inside f) : f ≠ 0 :=
  ne_zero_of_dvd_ne_zero (nonzero K) h

theorem inside.split {f : K[X]} (h : inside f) : Splits (RingHom.id K) f :=
  splits_of_splits_of_dvd _ (nonzero K) split_ground h

theorem inside.distinct {f : K[X]} (h : inside f) : f.roots.Nodup := by
  letI := Fintype.ofFinite K
  have t := roots.le_of_dvd (nonzero K) h
  rw [ground,Nat.card_eq_fintype_card,FiniteField.roots_X_pow_card_sub_X] at t
  exact Multiset.nodup_of_le t (Finset.nodup _)

theorem inside.exists {f : K[X]} (h : inside f) :
    0 < f.natDegree ↔ ∃ x, f.IsRoot x := by
  rw [← splits_iff_card_roots.mp h.split,Multiset.card_pos_iff_exists_mem]
  simp only [mem_roots h.ne]

def start (f : K[X]) := EuclideanDomain.gcd f (power f X (Nat.card K) - X)

theorem start_inside (f : K[X]) : inside (start f) := by
  have a : start f ∣ X^Nat.card K - power f X (Nat.card K) :=
    (EuclideanDomain.gcd_dvd_left _ _).trans (congruent f X (Nat.card K))
  have h := dvd_add a (EuclideanDomain.gcd_dvd_right _ _)
  rw [sub_add_sub_cancel] at h
  exact h

theorem start_root (f : K[X]) (x : K) : (start f).IsRoot x ↔ f.IsRoot x := by
  letI := Fintype.ofFinite K
  rw [start,isRoot_gcd_iff_isRoot_left_right]
  apply and_iff_left_of_imp
  intro h
  rw [IsRoot,eval_sub,value h,eval_X,Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]

end QIso.FieldRoot
