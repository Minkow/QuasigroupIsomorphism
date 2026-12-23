import Quasigroup.SmallAction

/-! State the remaining geometric inputs directly on the finite
sum of lower central quotients, with actions by original group elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

namespace Segment
variable (V : Segment H s n M)

open Corners
variable {I : Type w} [Fintype I] {B : Frame (AddMonoid.End M) I}

def letters (V : Segment H s n M) (B : Frame (AddMonoid.End M) I) : Set G :=
  {g | ∀ i, Still B (V.rho g) i ∨ ∃ j a b, Local B (V.rho g) i j a b}

def Pairs (V : Segment H s n M) (B : Frame (AddMonoid.End M) I) :=
  ∀ i j u v, i ≠ j → u ≠ v → ∃ g ∈ Submonoid.closure (V.letters B),
    Fix B (V.rho g) ∧ Moves B (V.rho g) i u ∧ Moves B (V.rho g) j v

theorem in_monoid (p : x ∈ Submonoid.closure (V.letters B)) :
    V.rho x ∈ Submonoid.closure (elementary B V.L) := by
  induction p using Submonoid.closure_induction with
  | mem x m => exact Submonoid.subset_closure ⟨V.rename x,V.reverse x,m⟩
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul a b _ _ h k => rw [map_mul]; exact Submonoid.mul_mem _ h k

theorem mobile (p : V.Pairs B) : Mobile B V.L := by
  intro i j u v a b
  obtain ⟨x,m,r,q⟩ := p i j u v a b
  exact ⟨_,V.in_monoid m,r,q⟩

structure Layout (V : Segment H s n M) (g : I → G) where
  frame : Frame (AddMonoid.End M) I
  turns : V.Turns frame g
  pairs : V.Pairs frame
  spans : H ≤ ⁅closure (V.fixesSpare frame),H⁆

variable {V} {g : I → G} {A : Finset ℕ}

def Layout.witness (d : V.Layout g)
    (small : ∀ j, 0 < j → j ∉ A → PairFixed H g j)
    (last : level H (s+n+1) ≠ level H (s+n+2)) :
    Run (AddMonoid.End M) I A n :=
  d.turns.axes.run V.closed (V.mobile d.pairs) (V.derived d.spans)
    (fun _ p m => d.turns.split p (small _ p m)) (V.word last)

theorem Layout.window (d : V.Layout g)
    (small : ∀ j, 0 < j → j ∉ A → PairFixed H g j)
    (last : level H (s+n+1) ≠ level H (s+n+2)) :
    Window.{v,w} A n := ⟨_,_,_,_,⟨d.witness small last⟩⟩

end Segment
end QIso.Weighted
