import Quasigroup.ListedBlocks
import Quasigroup.DivisionKernel

/-! A bounded quotient tour, a common kernel generator list and
a partition to process in each representative coset. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

structure Plan (G : Type u) (X : Type v) where
  reps : List G
  ker : List G
  parts : List (List X)

def plan (S : List G) (U : List X) : Plan G X :=
  let R := relation S U
  ⟨representatives S U.toFinset R,generators S U.toFinset R,pieces U R⟩

structure Sound (β : ℕ) (S : List G) (U : List X) (P : Plan G X) : Prop where
  sub : groupOf P.ker ≤ groupOf S
  inside : ∀ t ∈ P.reps, t ∈ groupOf S
  factors : ∀ g ∈ groupOf S, ∃ t ∈ P.reps, t⁻¹*g ∈ groupOf P.ker
  cover : ∀ x, x ∈ U ↔ ∃ V ∈ P.parts, x ∈ V
  valid : ∀ V ∈ P.parts, Invariant P.ker V.toFinset
  positive : ∀ V ∈ P.parts, 0 < V.toFinset.card
  smaller : ∀ V ∈ P.parts, V.toFinset.card < U.toFinset.card
  stable_size : ∀ V ∈ P.parts, V.length ≤ U.length
  generators : P.ker.length ≤ 2*S.length*P.reps.length
  price : P.reps.length * (P.parts.map (fun V => V.toFinset.card^(β+1))).sum ≤
    U.toFinset.card^(β+1)

open Factors
variable {U : List X}
variable {n β : ℕ} (bound : Bound S X β n) (cap : U.toFinset.card ≤ n)
include bound cap

theorem plan_sound (inv : Invariant S U.toFinset) (size : 1 < U.toFinset.card) :
    Sound β S U (plan S U) := by
  let D := U.toFinset
  let R := relation S U
  let p : Division S D R := ⟨maximal inv size,inv⟩
  let P := plan S U
  have small : Small (groupOf S) p.whole ((blocks D R).card^(blocks D R).card) :=
    fun T h e => (p.small T h e).trans p.universal
  obtain ⟨f,d⟩ := closed p.test small
  have kernel : groupOf P.ker = groupOf S ⊓ p.whole := cut p.test f d
  refine ⟨kernel.le.trans inf_le_left,f.inside,fun _ h => factor p.test f d h,
    pieces_cover p.toPartition,?_,?_,?_,?_,(raw_count _ _ _).le,?_⟩
  · intro V m g hg
    have t : g ∈ groupOf P.ker := hg
    rw [kernel] at t
    exact p.on_block t.2 ⟨_,listed_piece m⟩
  · exact fun V m => Finset.card_pos.mpr (p.block_nonempty ⟨_,listed_piece m⟩)
  · exact fun V m => p.smaller ⟨_,listed_piece m⟩
  · exact fun V m => (before m).length_le
  change P.reps.length * ((pieces U R).map (fun V => V.toFinset.card^(β+1))).sum ≤ D.card^(β+1)
  rw [weight_list]
  exact (Nat.mul_le_mul_right _ (p.small P.reps f.inside f.unique)).trans
    (p.total_price (bound S le_rfl D R cap p))

end QIso.Soluble
