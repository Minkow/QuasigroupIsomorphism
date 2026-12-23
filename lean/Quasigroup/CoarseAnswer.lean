import Quasigroup.ParallelGraph
import Quasigroup.ShiftRepair

/-! What can be deduced from just the answer on marked positions.
The representative need not preserve the original coloring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable {P : Action G I A R}
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k}

open Short Schreier Glue
variable {b c : Pattern I R Z} {u : G} {S : List G}

structure CoarseAnswer (P : Action G I A R) (φ : ∀ k, R →+ B k)
    (b c : Pattern I R Z) (u : G) (S : List G) : Prop where
  valid : (reply (some (u,S))).Correct (P.Coarse φ b c)

theorem rejected (h : (reply (none : State G)).Correct (P.Coarse φ b c)) :
    (reply (none : State G)).Correct (P.Exact b c) :=
  fun g => ⟨fun m => (h g).mp (m.coarse φ),False.elim⟩

namespace CoarseAnswer
variable (h : P.CoarseAnswer φ b c u S)
include h

theorem rep : P.Coarse φ b c u := Reply.contains h.valid

theorem right (g : G) : g ∈ groupOf S ↔ P.Coarse φ b b g := by
  have t := h.valid (u*g)
  change _ ↔ u⁻¹*(u*g) ∈ groupOf S at t
  rw [inv_mul_cancel_left] at t
  rw [←t,←paint_iff,←paint_iff]
  have m := (P.paint_iff φ b c u).mpr h.rep
  exact forall_congr' fun i => by rw [mul_smul,← m]

theorem stable : ∀ g ∈ groupOf S, P.Labels b b g :=
  fun g m => ((h.right g).mp m).1

def live := P.restrict b (groupOf S) h.stable

theorem below {N : Subgroup G} (d : P.Layer N) : N ≤ groupOf S := by
  intro n m
  obtain ⟨a,e⟩ := d.offset n m
  exact (h.right n).mpr ((P.paint_iff φ b b n).mp
    fun i => by rw [P.kills φ (d.fix n m) e])

theorem layer {N : Subgroup G} (d : P.Layer N) : h.live.Layer (N.subgroupOf (groupOf S)) := by
  have t (n : groupOf S) (m : n.val ∈ N) (a) (e : P.offset n.val = imageRows P.L a) :=
    P.restrict_translation b (groupOf S) h.stable (g := n) (d.fix _ m) e
  constructor
  · intro n m
    obtain ⟨a,e⟩ := d.offset _ m
    exact (t n m a e).1
  · intro n m
    obtain ⟨a,e⟩ := d.offset _ m
    exact ⟨a,(t n m a e).2⟩
  intro a
  obtain ⟨n,m,e⟩ := d.lift a
  exact ⟨⟨n,h.below d m⟩,m,(t _ m a e).2⟩

end CoarseAnswer

end Action
end QIso.Shifts
