import Quasigroup.TwoBatches
import Quasigroup.Intermediate

/-! The hypotheses of the component charge follow from the actual
terminal row groups, with exactly the coordinate costs of this layer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active
universe u v w t r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)]
    {M : V.Names → Type w} [∀ i, Group (M i)]

open Consistency Consistency.Network Factors

def factorsAt (D : SimpleBuild K) (x : α) := D.positions (V.label x)

omit [Fintype α] in
theorem cover (D : SimpleBuild K) (i : D.Index) : ∃ x, i ∈ factorsAt D x := by
  obtain ⟨x,h⟩ := Quotient.mk_surjective i.fst
  exact ⟨x,by rw [factorsAt,show V.label x = _ from h]; exact D.exists_at i⟩

variable {A : V.Groups a K} [Subsingleton (K V.zero)] (r : Maintains A)
    (enough : 3 ≤ a) (D : SimpleBuild K) (full : A.Full)

include r enough in
theorem forced_kernel : Forced P (factorsAt D) (D.initial full 1) := by
  intro s t x y
  obtain ⟨m,rfl⟩ := (D.kernel full).surjective s
  obtain ⟨n,rfl⟩ := (D.kernel full).surjective t
  intro hy hz
  apply (D.unpack_eq (V.label x) m.val n.val).mpr
  exact r.two enough _ _ x y ((D.unpack_eq _ _ _).mp hy) ((D.unpack_eq _ _ _).mp hz)

include r enough D full in
theorem kernel_cost :
    (Fintype.card α:ℝ)*Real.logb 2 (Nat.card A.kernel) ≤
      2 * ∑ x, Real.logb 2 (Nat.card (K (V.label x))) := by
  let Q := D.network full 1
  letI := Fintype.ofFinite Q.Part
  have h := Q.total_charge P (factorsAt D) (D.kernel full 1)
    (forced_kernel r enough D full) (cover D)
  rw [Nat.card_congr (D.kernel full)]
  simpa only [factorsAt,D.bits] using h

end QIso.Glue.Family

namespace QIso.Glue.Family
open Active Factors
universe u
variable {α H G : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {K : V.Names → Type u} [∀ i, Group (K i)] [Subsingleton (K V.zero)]
    {A : V.Groups a K} [Group G] [Group H]

theorem layer_step (r : Maintains A) (enough : 3 ≤ a) (D : SimpleBuild K) (full : A.Full)
    (f : H →* G) (lift : f.ker ↪ A.kernel) {e : α → ℝ}
    (pay : ∀ x, Real.logb 2 (Nat.card (K (V.label x))) ≤ e x) : Transition P G H e :=
  .layer (D.network full 1) (factorsAt D) (forced_kernel r enough D full) (cover D)
    f (lift.trans (D.kernel full).toEmbedding) (fun x => (D.bits _).trans_le (pay x))

end QIso.Glue.Family
