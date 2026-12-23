import Quasigroup.RotationScan
import Quasigroup.ShiftLabels

/-! Full equivalence between position transport and a label test
together with affine equalities on the free rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

open Finset
variable [DecidableEq Z] [Fintype X]

variable [NeZero n] [Finite A] [Module (ZMod n) A]

def pattern (A : Type v) [AddCommGroup A] {X : Type w} [Fintype X] [AddAction A X]
    (d : Code (ZMod n) (Z → ℤ)) (f : X → Z) :
    Pattern (Row A X (ZMod n)) (ZMod n) (ZMod n → Z → ℤ) :=
  ⟨fun i => d.tag (string f i),fun i => d.shift (string f i)⟩

omit [Finite A] [Module (ZMod n) A] [NeZero n] in
theorem is_live (c : Code (ZMod n) (Z → ℤ)) (f : X → Z) (i : Row A X (ZMod n)) :
    (pattern A c f).live i ↔ c.free (string f i) = true := by
  change (c.tag (string f i)).isSome = true ↔ _
  cases h : c.free (string f i) <;> simp [Code.tag,h]

namespace Normalizer
variable (d : Normalizer G A X) (c : Code (ZMod n) (Z → ℤ))

theorem encode (f h : X → Z) (g : G) :
    (d.rows (ZMod n)).Exact (pattern A c f) (pattern A c h) g ↔
      ∀ x, f x = h (g • x) := by
  rw [←d.reads_match (n := n)]
  have k (i : Row A X (ZMod n)) := c.match_iff (string f i)
    (string h (d.send g i)) (d.offset g i)
  constructor
  · rintro ⟨l,t⟩ i
    exact (k i).mpr ⟨l i,fun m => t i ((is_live _ _ _).mpr m)⟩
  intro p
  exact ⟨fun i => ((k i).mp (p i)).1,
    fun i m => ((k i).mp (p i)).2 ((is_live _ _ _).mp m)⟩

end Normalizer
end QIso.Shifts
