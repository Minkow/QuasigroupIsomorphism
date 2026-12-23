import Quasigroup.CornerCut

/-! Blocks attainable at every ordered pair form an additive
subgroup. Their associative products are realized by Lie brackets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

def block (B : Frame R I) (L : ℕ → AddSubgroup R) (n : ℕ) : AddSubgroup R where
  carrier := {x | ∀ i j, i ≠ j → ∃ y ∈ L n, B.entry y i j = x}
  zero_mem' := fun _ _ _ => ⟨0,(L n).zero_mem,by simp [Frame.entry]⟩
  add_mem' := by
    intro a b h k i j d
    obtain ⟨x,hx,p⟩ := h i j d
    obtain ⟨y,hy,q⟩ := k i j d
    exact ⟨x+y,(L n).add_mem hx hy,by rw [←p,←q]; simp [Frame.entry,mul_add,add_mul]⟩
  neg_mem' := by
    intro a h i j d
    obtain ⟨x,hx,p⟩ := h i j d
    exact ⟨-x,(L n).neg_mem hx,by rw [←p]; simp [Frame.entry]⟩

theorem obtain_at (h : x ∈ block B L n) (d : i ≠ j) :
    ∃ y ∈ L n, B.entry y i j = x := h i j d

namespace Graded
variable (h : Graded B L)
include h

theorem multiply (p : x ∈ block B L n) (q : y ∈ block B L m) :
    x*y ∈ block B L (n+m) := by
  intro i j d
  obtain ⟨k,ik,jk⟩ := B.fresh i j
  obtain ⟨a,ha,ea⟩ := obtain_at p ik
  obtain ⟨b,hb,eb⟩ := obtain_at q jk.symm
  obtain ⟨c,hc,f,g⟩ := h.isolate hb jk.symm
  refine ⟨_,h.bracket ha hc,?_⟩
  rw [B.sub,Frame.entry,Frame.entry,←mul_assoc (B.g i) c a,g i ik d,zero_mul,zero_mul,
    sub_zero,←mul_assoc (B.g i) a c,mul_assoc _ c,f,eb,←mul_assoc,←ea]
  rfl

end Graded

end QIso.Corners
