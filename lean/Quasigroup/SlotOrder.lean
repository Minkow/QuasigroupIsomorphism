import Quasigroup.OrderCutoff
import Quasigroup.TensorProblem

/-! The order comparison needs only action evaluation on the vector
list.  At most one witness beyond the cutoff is stored. -/
set_option autoImplicit false
namespace QIso.Tensor.SmallSlot
open Schreier Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  [DecidableEq X] (L : List X) (S : List G) (b : ℕ)

def identityOn (g : G) := L.all fun x => decide (g • x = x)
def trace := tour (identityOn L) S b

theorem order_trace : (trace L S b).length ≤ b+1 := grow_bound _ _ [1] b

variable (all : ∀ x, x ∈ L)
include all
theorem identity_ok (g : G) : identityOn L g = true ↔ g ∈ kernel G X := by
  rw [identityOn,List.all_eq_true]
  constructor
  · intro e
    apply MonoidHom.mem_ker.mpr
    exact AddEquiv.ext (fun x => of_decide_eq_true (e x (all x)))
  exact fun h x _ => decide_eq_true (fixes ⟨g,h⟩ x)

theorem order_test [Finite G] (gen : groupOf S = ⊤) :
    (trace L S b).length ≤ b ↔ Nat.card (action G X).range ≤ b :=
  cutoff _ (identity_ok L all) gen b

end QIso.Tensor.SmallSlot

namespace QIso.Tensor.Problem
universe u v w
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}

theorem positive_of_large {k : ℕ} (large : p^k < Nat.card (SmallSlot.action Q.G Q.X).range) :
    0 < Q.a := by
  by_contra! zero
  letI : Subsingleton Q.X := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
  have tiny : Subsingleton ↥(SmallSlot.action Q.G Q.X).range :=
    ⟨fun _ _ => Subtype.ext (AddEquiv.ext (fun _ => Subsingleton.elim _ _))⟩
  have e := (Nat.card_eq_one_iff_unique.mpr ⟨tiny,inferInstance⟩)
  rw [e] at large
  exact large.not_ge (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)

end QIso.Tensor.Problem
