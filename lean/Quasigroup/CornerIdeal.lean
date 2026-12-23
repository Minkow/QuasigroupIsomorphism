import Quasigroup.CornerShear

/-! One cut suffices to multiply a moving block on either side by
a coefficient of an elementary change of basis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {s : R}

namespace Local
variable (p : Local B s i j a b) (h : Graded B L) (o : Off B L)
include p h o

theorem left (f : Renames L s) (m : x ∈ block B L 1) : a*x ∈ block B L 1 := by
  obtain ⟨k,u,v⟩ := B.fresh i j
  obtain ⟨w,t,c⟩ := obtain_at m v
  obtain ⟨z,q,l⟩ := h.project t j
  obtain ⟨y,r,e⟩ := f _ q
  have clear : B.entry z i k = 0 :=
    l.kill _ _ (B.disjoint _ _ p.diff) (B.disjoint _ _ v)
  have keep : B.entry z j k = x := (l.row _ (B.disjoint _ _ v)).trans c
  have eq := p.apply_left e k (p.others k u v)
  rw [clear,zero_add,keep] at eq
  exact eq ▸ o y r i k u

theorem right (f : Reversible L s) (m : x ∈ block B L 1) : x*b ∈ block B L 1 := by
  obtain ⟨k,u,v⟩ := B.fresh i j
  obtain ⟨w,t,c⟩ := obtain_at m v.symm
  obtain ⟨z,q,l⟩ := h.project t j
  obtain ⟨y,r,e⟩ := f _ q
  have clear : B.entry z k i = 0 :=
    l.kill _ _ (B.disjoint _ _ v.symm) (B.disjoint _ _ p.diff.symm)
  have keep : B.entry z k j = x := (l.column _ (B.disjoint _ _ v.symm)).trans c
  have eq := p.apply_right e k (p.others k u v)
  rw [clear,zero_add,keep] at eq
  exact eq.symm ▸ o y r k i u.symm

theorem delta (f : Renames L s) (r : Reversible L s)
    (mx : x ∈ L 1) (my : y ∈ L 1) (e : y*s = s*x) :
    B.entry y i i - B.entry x i i ∈ block B L 1 := by
  have first := p.left h o f (o _ mx j i p.diff.symm)
  have second := p.right h o r (o _ my i j p.diff)
  have eq : B.entry y i i - B.entry x i i = a*B.entry x j i - B.entry y i j*b := by
    rw [←sub_eq_iff_eq_add.mpr (p.diagonal e)]
    abel
  rw [eq]
  exact (block B L 1).sub_mem first second

end Local

end QIso.Corners
