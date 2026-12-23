import Quasigroup.JointConjugates

/-! A failed test at the zero vector leaves a gap in possible
ranks. Conjugation of a proper invariant subspace moves its rank strictly
towards the middle on taking either the sum or the intersection. -/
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

theorem NoSplit.gap (h : NoSplit H) (s : Stable H U) :
    4*dim U < Q.a ∨ 3*Q.a < 4*dim U := by
  have e : finrank (ZMod p) (Q.X ⧸ U) + dim U = Q.a := U.finrank_quotient_add_finrank
  by_contra! d
  apply h
  refine ⟨0,U,(fun g x hx => s ⟨g.val,g.property.1⟩ x hx),d.2,?_⟩
  change 4 * finrank (ZMod p) (Q.X ⧸ U) ≤ 3*Q.a
  omega

abbrev distance (U : Submodule (ZMod p) Q.X) := max (dim U) (Q.a - dim U)

theorem interior {W : Submodule (ZMod p) Q.X} (pos : 0 < dim W) (small : dim W < Q.a) :
    W ≠ ⊥ ∧ W ≠ ⊤ := by
  constructor
  · exact fun h => pos.ne' (Submodule.finrank_eq_zero.mpr h)
  rintro rfl
  exact small.ne (by simp [dim,a])

theorem NoSplit.closer (h : NoSplit H) (n : H.Normal) (r : Q.Irreducible)
    (s : Stable H U) (lo : U ≠ ⊥) (hi : U ≠ ⊤) :
    ∃ W : Submodule (ZMod p) Q.X, Stable H W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧ distance W < distance U := by
  obtain ⟨g,x,hx,d⟩ := escapes r lo hi
  have up : U < U ⊔ tr g U :=
    lt_of_le_not_ge le_sup_left fun e => d (e ((show tr g U ≤ U ⊔ tr g U from le_sup_right) (tr_mem g hx)))
  have strict : dim U < dim (U ⊔ tr g U) := Submodule.finrank_lt_finrank_of_lt up
  have sum : dim (U ⊔ tr g U) + dim (U ⊓ tr g U) = dim U + dim U := by
    exact (U.finrank_sup_add_finrank_inf_eq (tr g U)).trans (congrArg (dim U + ·) (tr_eq g U))
  have cap : dim (U ⊔ tr g U) ≤ Q.a := Submodule.finrank_le _
  rcases h.gap s with a | b
  · have t := interior (W := U ⊔ tr g U) (by omega) (by omega)
    exact ⟨_,s.sum (s.tr n g),t.1,t.2,by unfold distance; omega⟩
  have t := interior (W := U ⊓ tr g U) (by omega) (by omega)
  exact ⟨_,s.meet (s.tr n g),t.1,t.2,by unfold distance; omega⟩

end QIso.Tensor.Problem
