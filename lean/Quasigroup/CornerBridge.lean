import Quasigroup.CornerRealize
import Mathlib.Tactic.Abel

/-! Collapse a traversal through the fixed summand. All terms through
moving summands are already realizable and can be subtracted at once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

def fixedTerm (B : Frame R I) (x y : R) (i j : I) := B.g i*x*B.o*(y*B.f j)
def moving (B : Frame R I) (x y : R) (i j : I) := ∑ k, B.entry x i k * B.entry y k j

structure Steps (B : Frame R I) (L : ℕ → AddSubgroup R) : Prop extends Graded B L where
  zero : ∀ x ∈ L 1, B.o*x*B.o = 0
  all : ∀ x ∈ L 1, ∀ i j, B.entry x i j ∈ block B L 1
  row : ∀ x ∈ L 1, ∀ i j, ∃ y ∈ L 1, B.g j*y*B.o = B.g i*x*B.o
  col : ∀ x ∈ L 1, ∀ i j, ∃ y ∈ L 1, B.o*y*B.f j = B.o*x*B.f i

theorem summing {H : AddSubgroup R} {F : I → R} (h : ∀ k, F k ∈ H) : ∑ k, F k ∈ H :=
  Finset.sum_induction F (· ∈ H) (fun _ _ => H.add_mem) H.zero_mem (fun k _ => h k)

namespace Steps
variable (h : Steps B L)
include h

theorem direct (p : x ∈ L 1) (q : y ∈ L 1) (i j : I) :
    moving B x y i j ∈ block B L 2 := by
  unfold moving
  apply summing
  intro k
  exact h.multiply (h.all _ p i k) (h.all _ q k j)

theorem fixed (p : x ∈ L 1) (q : y ∈ L 1) (i j : I) :
    fixedTerm B x y i j ∈ block B L 2 := by
  intro u v d
  obtain ⟨a,ha,r⟩ := h.row x p i u
  obtain ⟨b,hb,s⟩ := h.col y q j v
  obtain ⟨c,hc,t⟩ := h.project hb v
  have z : fixedTerm B c a u v = 0 := by
    rw [fixedTerm,t.kill _ _ (B.disjoint _ _ d) (B.og _),zero_mul]
  have f : fixedTerm B a c u v = fixedTerm B x y i j := by
    rw [fixedTerm,fixedTerm,r,mul_assoc _ B.o,mul_assoc _ B.o,
      ←mul_assoc B.o,t.column _ (B.of' _),s,mul_assoc B.o]
  have g := (block B L 2).sub_mem (h.direct ha hc u v) (h.direct hc ha u v)
  obtain ⟨w,hw,e⟩ := obtain_at g d
  refine ⟨_,(L 2).sub_mem (h.bracket ha hc) hw,?_⟩
  rw [B.sub,e,B.sub,B.product,B.product]
  change fixedTerm B a c u v + moving B a c u v - (fixedTerm B c a u v + moving B c a u v)
    - (moving B a c u v - moving B c a u v) = _
  rw [z,f]
  abel

theorem two (p : x ∈ L 1) (q : y ∈ L 1) (i j : I) :
    B.entry (x*y) i j ∈ block B L 2 := by
  rw [B.product]
  exact (block B L 2).add_mem (h.fixed p q i j) (h.direct p q i j)

end Steps

end QIso.Corners
