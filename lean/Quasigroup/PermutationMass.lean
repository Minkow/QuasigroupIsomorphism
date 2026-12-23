import Quasigroup.PrimitivePerm
import Quasigroup.AboveSocle

/-!
# The full permutation induction

The identity Σ (|B| − 1) + (number of blocks − 1) = m − 1 works
also for unequal blocks. The primitive input is just the cost of the action.
It follows either from the primitive order bound or from the
product-action trichotomy used for the least-index estimate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv Overlap Finset
universe u
variable {α β : Type u} [Fintype α] [Fintype β] {J : Subgroup (Perm α)}

theorem fibre_smaller (P : Blocks J.subtype β) (many : 1 < Fintype.card β) (b : β) :
    Fintype.card ↥(P.Fibre b) < Fintype.card α := by
  haveI := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,hx⟩ := P.onto c
  exact Fintype.card_subtype_lt (x := x)
    (fun h => hc (hx.symm.trans h))

theorem fibre_sum (P : Blocks J.subtype β) :
    ∑ b, (Fintype.card ↥(P.Fibre b) : ℝ) = Fintype.card α := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv P.q)
  rw [Fintype.card_sigma] at h
  exact_mod_cast h

theorem perm_partition (P : Blocks J.subtype β)
    (small : ∀ b, permWeight.total (P.part b).range ≤ 4*((Fintype.card ↥(P.Fibre b) : ℝ)-1))
    (quot : permWeight.total P.act.range ≤ 4*((Fintype.card β : ℝ)-1)) :
    permWeight.total J ≤ 4*((Fintype.card α : ℝ)-1) := by
  have detect (g : P.K) (h : ∀ b ∈ univ, P.part b g = 1) : g = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact (P.part_kernel _ g).mp (MonoidHom.mem_ker.mpr (h (P.q a) (mem_univ _))) a rfl
  have bound := (Weight.subdirect (Weight.plus_positive omega_positive) univ P.part detect).trans
    (sum_le_sum (fun b _ => small b))
  rw [← mul_sum,sum_sub_distrib,fibre_sum P,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
  rw [permWeight.image P.act]
  exact (add_le_add bound quot).trans (le_of_eq (by ring))

def PrimitivePrice :=
  ∀ (α : Type u) [Fintype α] (J : Subgroup (Perm α)) [Nontrivial J],
    MulAction.IsPreprimitive J α → permWeight.total J ≤ 4*((Fintype.card α : ℝ)-1)

theorem PrimitiveOrder.price (order : PrimitiveOrder.{u}) : PrimitivePrice.{u} := by
  intro α _ J _ prim
  exact primitive_perm J order prim

theorem perm_mass (order : PrimitivePrice.{u}) [Nonempty α] (J : Subgroup (Perm α)) :
    permWeight.total J ≤ 4*((Fintype.card α : ℝ)-1) := by
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h m ih =>
    rcases subsingleton_or_nontrivial J with t|t
    · rw [(permWeight.series J).trivial]
      have hp : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by rw [← h]; exact Fintype.card_pos)
      linarith
    by_cases prim : MulAction.IsPreprimitive J α
    · rw [← h]
      exact order _ J prim
    obtain ⟨B,f,P,many,less⟩ := partition_of_nonprimitive prim
    haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp many
    rw [← h]
    apply perm_partition P
    · intro b
      haveI := P.one_fibre b
      exact ih _ ((fibre_smaller P many b).trans_eq h) _ rfl
    · exact ih _ (less.trans_eq h) _ rfl

theorem PrimitivePrice.permutation (order : PrimitivePrice.{u}) :
    PermutationBound.{u} 4 := by
  intro I f H
  rcases isEmpty_or_nonempty I with t|t
  · haveI : Subsingleton H := inferInstance
    rw [omega_soluble]
    positivity
  · exact (omegaWeight.le_plusCyclic.trans (perm_mass order H)).trans (by linarith)

theorem soluble_permutation (order : PrimitivePrice.{u}) [Nonempty α]
    (J : Subgroup (Perm α)) [IsSolvable J] :
    bits J ≤ 4*((Fintype.card α : ℝ)-1) := by
  rw [← perm_soluble]
  exact perm_mass order J

end QIso.Factors
