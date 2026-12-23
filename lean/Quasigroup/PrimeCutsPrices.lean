import Quasigroup.PrimeCutsVolume

/-! Exact simultaneous index bound before taking binary logarithms. A single power of the original product of sizes pays for all projections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

abbrev projections (i : I) : Projection G (B i).W := (D i).read (B i)

def start := ⨅ i, (D i).view.ker
def kernel := ⨅ i, (core (D i).p (D i).X).comap (D i).view

omit [Fintype I] in
theorem enclosure [Finite G] :
    Gap (kernel D) ((combined (projections D B)).ker.map (joint (projections D B)).subtype) := by
  rw [ambient_kernel]
  exact Gap.meet (fun i => (D i).gap (B i))

omit [Fintype I] in
theorem exact (k : ∀ i, (B i).cut.ambient = core (D i).p (D i).X) :
    (combined (projections D B)).ker.map (joint (projections D B)).subtype = kernel D := by
  rw [ambient_kernel]
  exact iInf_congr (fun i => (D i).hidden (B i) (k i))

omit [Fintype I] in
theorem joint_le [Finite G] : kernel D ≤ joint (projections D B) := by
  exact (enclosure D B).lower.trans (map_subtype_le _)

variable {D} (m : volume D ≤ 2^a)
include m in
theorem pieces [Finite G] :
    (∏ i, (projections D B i).cut.index) ≤ 2^(exponent a l * a) := by
  calc
    _ ≤ ∏ i, ((D i).p ^ (D i).d) ^ exponent a l := by
      refine Finset.prod_le_prod' (fun i _ => ?_)
      change (B i).cut.domain.index ≤ _
      apply (B i).index.trans
      rw [←pow_mul,Nat.mul_comm (D i).d]
      exact Nat.pow_le_pow_right (Fact.out : (D i).p.Prime).pos
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (log_monotone (dimension m i)) _))
    _ = volume D ^ exponent a l := Finset.prod_pow _ _ _
    _ ≤ (2^a) ^ exponent a l := Nat.pow_le_pow_left m _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]

include m in
theorem price [Finite G] : (joint (projections D B)).index ≤ 2^(exponent a l * a) :=
  (Isolation.index _).trans (pieces B m)

theorem few : l * ∑ i, Fintype.card (B i).A.I ≤ ∑ i, (D i).d := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (B i).A.few)

theorem degrees :
    (∏ i, ((D i).p ^ (∑ j, ((B i).A.T j).degree))) ^ l ≤ volume D := by
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i _
  rw [←pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (Fact.out : (D i).p.Prime).pos (B i).A.degree_mass

theorem points : (∏ i, (D i).p ^
    (∑ j, ((B i).A.T j).degree * ((B i).U j).A.width)) ≤ volume D :=
  Finset.prod_le_prod' (fun i _ =>
    Nat.pow_le_pow_right (Fact.out : (D i).p.Prime).pos (B i).points)

end QIso.PrimeCuts

