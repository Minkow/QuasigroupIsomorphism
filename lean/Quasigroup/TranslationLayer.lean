import Quasigroup.AfterGraph
import Quasigroup.RowEncoding
import Quasigroup.RowCount
import Quasigroup.ParallelCost
import Quasigroup.ShiftCRT

/-! Pass directly from an abelian action to the parallel marked
positions. These statements include the case of a nonfaithful action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

namespace Normalizer
variable (d : Normalizer G A X)


open Short Schreier Glue
variable {d} {N : Subgroup G}
    {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)] {φ : ∀ k, ZMod n →+ B k}

structure Represents (d : Normalizer G A X) (N : Subgroup G) : Prop where
  sound : ∀ g ∈ N, ∃ a, d.IsTranslation g a
  onto : ∀ a, ∃ g ∈ N, d.IsTranslation g a

namespace Represents
variable (r : d.Represents N)
include r

theorem layer (R : Type r) [AddCommGroup R] : (d.rows R).Layer N := by
  constructor
  · intro g m
    obtain ⟨a,h⟩ := r.sound g m
    exact translation_perm h R
  · intro g m
    obtain ⟨a,h⟩ := r.sound g m
    exact ⟨a,translation_offset h R⟩
  intro a
  obtain ⟨g,m,h⟩ := r.onto a
  exact ⟨g,m,translation_offset h R⟩

theorem removed (φ : ∀ k, ZMod n →+ B k) (g : G) (m : g ∈ N)
    (x : (d.rows (ZMod n)).Points φ) : g • x = x := by
  obtain ⟨a,h⟩ := r.sound g m
  exact (d.rows _).kills φ (translation_perm h _) (translation_offset h _) x

end Represents

variable [NeZero n] [Finite A] [Module (ZMod n) A] [Fintype K]
variable (d) (φ)
theorem count [Finite X] [∀ k, Finite (B k)] :
    Nat.card ((d.rows (ZMod n)).Points φ) ≤ Nat.card X + Nat.card X ^ 8 * ∑ k, Nat.card (B k) := by
  simpa only [Row.total] using (d.rows (ZMod n)).degree φ

variable [Fintype X] [DecidableEq Z] (c : Code (ZMod n) (Z → ℤ))

def colors (f : X → Z) := (d.rows (ZMod n)).paint φ (pattern A c f)

omit [Finite A] [Module (ZMod n) A] [Fintype K] [NeZero n] in
theorem marked (f h : X → Z) (g : G) :
    (∀ i, d.colors φ c f i = d.colors φ c h (g • i)) ↔
      (d.rows (ZMod n)).Coarse φ (pattern A c f) (pattern A c h) g :=
  (d.rows (ZMod n)).paint_iff φ _ _ _

end Normalizer
end QIso.Shifts
