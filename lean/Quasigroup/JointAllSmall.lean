import Quasigroup.JointCover
import Quasigroup.JointSmallVectors

/-! When the normal restriction is reducible, failure of every
ambient test forces every cyclic subspace to have rank below one quarter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}


theorem MinHull.proper (d : MinHull H x) (red : Reducible H p Q.X) : hull H x ≠ ⊤ := by
  obtain ⟨U,s,lo,hi⟩ := red
  obtain ⟨y,hy,nz⟩ : ∃ y ∈ U, y ≠ (0:Q.X) := by
    by_contra! t
    exact lo (bot_unique fun z hz => t z hz)
  have a := (d.2 y nz).trans (Submodule.finrank_mono (hull_le s hy))
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hi)
  intro e
  rw [dim,e] at a
  exact lt.not_ge a

theorem NoSplit.all_short (h : NoSplit (⊤ : Subgroup Q.G)) (r : Q.Irreducible)
    (n : H.Normal) (pos : 0 < Q.a) (red : Reducible H p Q.X) (x : Q.X) :
    4 * dim (hull H x) < Q.a := by
  obtain ⟨y,d⟩ := chooseMin H pos
  have t := d.double r n (d.proper red)
  have u : y ∈ shortSpace h n pos := (hull_gap h n y).resolve_right (by omega)
  have s : Stable ⊤ (shortSpace h n pos) := by
    intro g z hz
    change 4 * dim (hull H (g.val • z)) < Q.a
    rw [hull_rank n]
    exact hz
  have e := r.full s u d.1
  change x ∈ shortSpace h n pos
  rw [e]
  trivial

end QIso.Tensor.Problem
