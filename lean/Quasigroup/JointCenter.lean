import Quasigroup.JointIrreducible
import Quasigroup.JointMarginal

/-! The center of a surviving normal marginal acts freely on every
nonzero vector. In particular the center bound is a consequence of the
unsuccessful test and is not an extra recognition hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan Subgroup
abbrev singleMap := (SmallSlot.action Q.G Q.X).rangeRestrict
abbrev preimage (R : Subgroup Q.Marginal) := R.comap Q.singleMap

variable {Q} {R : Subgroup Q.Marginal}

theorem center_commutes (c : center R) (g : Q.preimage R) (x : Q.X) :
    c.val.val.val (g • x) = g • c.val.val.val x := by
  let a : R := ⟨Q.singleMap g.val,g.property⟩
  have h := mem_center_iff.mp c.property a
  have t : a.val.val * c.val.val.val = c.val.val.val * a.val.val :=
    congrArg (fun z : R => z.val.val) h
  exact DFunLike.congr_fun t.symm x

theorem center_bound_of_irreducible (pos : 0 < Q.a)
    (irr : ¬ Reducible (Q.preimage R) p Q.X) : Nat.card (center R) < p^Q.a := by
  haveI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨x,hx⟩ := exists_ne (0:Q.X)
  let code := fun c : center R => c.val.val.val x
  have inj : Function.Injective code := by
    intro a b e
    exact Subtype.ext (Subtype.ext (Subtype.ext (equal_scalar irr _ _
      (center_commutes a) (center_commutes b) hx e)))
  have miss : ¬ Function.Surjective code := by
    intro onto
    obtain ⟨c,hc⟩ := onto 0
    exact hx (c.val.val.val.injective (hc.trans (map_zero c.val.val.val).symm))
  have e : Nat.card Q.X = p^Q.a := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  rw [← e]
  letI := Fintype.ofFinite Q.X
  letI := Fintype.ofFinite (center R)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective code inj miss

theorem center_bound (r : Q.Irreducible) (pos : 0 < Q.a) (n : R.Normal)
    (h : NoSplit (Q.preimage R)) : Nat.card (center R) < p^Q.a :=
  center_bound_of_irreducible pos (h.restricted (n.comap Q.singleMap) r)

end QIso.Tensor.Problem
