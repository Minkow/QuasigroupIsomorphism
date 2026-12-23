import Quasigroup.JointOrbitHull

/-! A nonzero vector of minimum cyclic rank generates a simple
submodule. Its translates share this property. -/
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


def MinHull (H : Subgroup Q.G) (x : Q.X) : Prop :=
  x ≠ 0 ∧ ∀ y : Q.X, y ≠ 0 → dim (hull H x) ≤ dim (hull H y)

def MaxHull (H : Subgroup Q.G) (x : Q.X) : Prop :=
  ∀ y : Q.X, dim (hull H y) ≤ dim (hull H x)

theorem chooseMin (H : Subgroup Q.G) (pos : 0 < Q.a) : ∃ x, MinHull H x := by
  letI := Fintype.ofFinite Q.X
  haveI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨a,ha⟩ := exists_ne (0:Q.X)
  obtain ⟨v,e,h⟩ := Finset.exists_min_image (Finset.univ.filter (· ≠ (0 : Q.X)))
    (fun y => dim (hull H y)) ⟨a,by simp [ha]⟩
  exact ⟨v,(Finset.mem_filter.mp e).2,fun y hy => h y (by simp [hy])⟩

theorem chooseMax (H : Subgroup Q.G) : ∃ x, MaxHull H x := by
  letI := Fintype.ofFinite Q.X
  obtain ⟨v,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun y => dim (hull H y)) Finset.univ_nonempty
  exact ⟨v,fun y => h y (Finset.mem_univ _)⟩

theorem MinHull.move (h : MinHull H x) (n : H.Normal) (g : Q.G) : MinHull H (g • x) := by
  refine ⟨fun d => h.1 (MulAction.injective g (d.trans (smul_zero g).symm)),?_⟩
  rw [hull_rank n]
  exact h.2

theorem MinHull.apart (h : MinHull H x) (s : Stable H U) (miss : x ∉ U) :
    U ⊓ hull H x = ⊥ := by
  apply bot_unique
  intro y d
  by_contra w
  have lt : hull H y < hull H x := by
    apply lt_of_le_not_ge (hull_le hull_stable d.2)
    exact fun e => miss (hull_le s d.1 (e self_hull))
  exact (h.2 y w).not_gt (Submodule.finrank_lt_finrank_of_lt lt)

end QIso.Tensor.Problem
