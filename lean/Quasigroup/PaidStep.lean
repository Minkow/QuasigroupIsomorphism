import Quasigroup.NewKernel
import Quasigroup.SectionCap

/-! One exact extension pays simultaneously for all of its order on
a generating set and for its nonabelian sections averaged over points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w
variable {α B G H : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {K : V.Names → Type u} [∀ i, Group (K i)]
    {A : V.Groups a K} [Group B] [Group G] [Group H] {e : V.Names → ℝ}

structure Step (V : Family P) (G H : Type u) [Group G] [Group H]
    (e : V.Names → ℝ) : Prop where
  mass : Transition P G H (fun x => e (V.label x))
  order : ∀ Z, (∀ i, V.implies Z i) → bits H ≤ bits G + ∑ i ∈ Z, e i

namespace Step

variable [Finite G] [Finite H]

theorem extend (f : H →* G) : bits H ≤ bits G + bits f.ker := by
  have h := bits_extension f.rangeRestrict f.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict,add_comm] at h
  exact h.trans_le (add_le_add_right (bits_mono f.range.subtype Subtype.val_injective) _)

omit [Finite H] [Fintype α] in
theorem restrict (f : H →* G) (inj : Function.Injective f) (nn : ∀ i, 0 ≤ e i) :
    Step V G H e :=
  ⟨.restrict f inj (fun _ => nn _),fun _ _ =>
    (bits_mono f inj).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i))⟩

omit [Finite G] [Fintype α] in
theorem quotient (f : H →* G) (onto : Function.Surjective f) (nn : ∀ i, 0 ≤ e i) :
    Step V H G e :=
  ⟨.quotient f onto (fun _ => nn _),fun _ _ =>
    (bits_onto f onto).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i))⟩

variable [∀ i, Finite (K i)] [Subsingleton (K V.zero)]
    {π : H →* G} {D : Extension K π} {U : Subgroup H}

theorem terminal (r : Maintains A) (enough : 3 ≤ a) (full : A.Full)
    (leaf : entire K) (m : D.TrueKernel U A) (σ : G →* B)
    (pay : ∀ i, bits (K i) ≤ e i) :
    Step V σ.ker (after σ π U) e := by
  constructor
  · by_cases hp : prime K = 0
    · exact layer_step r enough (SimpleBuild.of_leaf leaf hp) full (forget σ π U)
        (m.iso σ).toEquiv.toEmbedding fun x => pay _
    refine .quiet (forget σ π U) ?_ (fun x => (bits_nonneg _).trans (pay _))
    intro x y
    apply (m.iso σ).injective
    rw [map_mul,map_mul]
    apply Subtype.ext
    funext i
    exact ((vector leaf hp).2 i).1 _ _
  intro Z roots
  refine (extend (forget σ π U)).trans (add_le_add le_rfl ?_)
  rw [bits,Nat.card_congr (m.iso σ).toEquiv]
  exact (root_bits r enough roots).trans (sum_le_sum fun i _ => pay i)

end Step
end QIso.Glue.Family
