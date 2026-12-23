import Quasigroup.UseReserve

/-! The invariant at each child, without a list of elementary steps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a n : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {A : V.Groups a K}

variable {G : Type w} [Group G] [Finite G] {H : Type t} [Group H] [Finite H]
    {b c d e : V.Names → ℝ}
namespace Funded

omit [Fintype α] in
theorem split : stock K = stock (upper K) + stock (lower K) := by
  funext i
  rw [Pi.add_apply]
  unfold stock bits
  conv_lhs => rw [(layer K i).card_eq_card_quotient_mul_card_subgroup,Nat.cast_mul,
    Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem begin [Subsingleton G] (bound : stock K ≤ b) : Funded V b G (stock K) :=
  (start (V := V) (G := G) (b := stock K) (fun _ => bits_nonneg _)).relax bound

variable (h : Funded V b G (stock K))
include h in
theorem cut (A : V.Groups a K) : Funded V b G (stock (fun i => ↥(A.unary i))) :=
  h.reduce (fun _ => bits_nonneg _) (fun i => bits_mono (A.emb i) Subtype.val_injective)

include h in
theorem coarse : Funded V b G (stock (upper K)) :=
  h.reduce (fun _ => bits_nonneg _) (fun i => bits_onto (π K i) (QuotientGroup.mk'_surjective _))

variable {B : Type*} [Group B] {f : H →* G} {D : Extension (upper K) f}
    {U : Subgroup H} {σ : G →* B}

theorem fine [Subsingleton (K V.zero)]
    (entry : Funded V b σ.ker (stock K)) (r : Maintains A) (enough : 3 ≤ a)
    (full : A.Full) (m : D.TrueKernel U (A.coarse (π K))) :
    Funded V b (after σ f U) (stock (lower K)) := by
  haveI : Subsingleton (upper K V.zero) :=
    (QuotientGroup.mk'_surjective (layer K V.zero)).subsingleton
  rw [split] at entry
  exact entry.paid (fun _ => bits_nonneg _)
    (r.project (prime K) _ (fun i => ker i) full) enough m

end Funded
end QIso.Glue.Family
