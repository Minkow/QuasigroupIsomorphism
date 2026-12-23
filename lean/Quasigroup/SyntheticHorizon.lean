import Quasigroup.SyntheticCone

/-! Choose a maximal proper line-closed set. Its complement is the affine part even when the supplied rank has been truncated. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}

structure Horizon (P : Space) where
  H : Finset P.X
  proper : Proper H
  meets : ∀ x, x ∉ H → ∀ y, ∃ e ∈ H, On x e y

abbrev Pt (h : Horizon P) := {x : P.X // x ∉ h.H}
abbrev Dir (h : Horizon P) := {x : P.X // x ∈ h.H}

variable {h : Horizon P} {o i j : Pt h} {r s : Dir h}

theorem distinguished (o : Pt h) (r : Dir h) : o.val ≠ r.val := by
  intro e
  exact o.property (e.symm ▸ r.property : o.val ∈ h.H)

theorem outside (a : P.X) (g : a ∉ h.H) (b : P.X) (y : b ∈ h.H)
    (e : On a b c) (n : b ≠ c) : c ∉ h.H :=
  fun t => g (h.proper.2.1 t y (e.turn n))

theorem third_pt (o : Pt h) (r : Dir h) :
    ∃ i : Pt h, o ≠ i ∧ On o.val r.val i.val := by
  obtain ⟨c,e,n,m⟩ := other (distinguished o r)
  exact ⟨⟨c,outside _ o.property _ r.property e m⟩,
    fun t => n (congrArg Subtype.val t),e⟩

theorem affine_spans (S : Finset P.X) (all : ∀ x : Pt h, P.R.Has S x.val) :
    P.R.Spans S univ := by
  intro y _
  by_cases t : y ∈ h.H
  · obtain ⟨o,w⟩ := h.proper.2.2
    obtain ⟨i,n,e⟩ := third_pt ⟨o,w⟩ ⟨y,t⟩
    exact (e.spin (mt Subtype.ext n)).join (all _) (all _)
  exact all ⟨y,t⟩

theorem away (h : Horizon P) (n : P.R.r S ≤ 3) : ∃ i : Pt h, ¬ P.R.Has S i.val := by
  by_contra! all
  exact ((affine_spans S all).bound.trans n).not_gt P.law.dimension

end QIso.Geometry.Synthetic

