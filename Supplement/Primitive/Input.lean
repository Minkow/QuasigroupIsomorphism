import Supplement.Primitive.Budget
import Supplement.Primitive.Inner

/-!
# Order estimates on one almost simple component

For a nonalternating simple T the group J lies between the inner
and full automorphism groups. The subgroup B gives a faithful
primitive coset action. Only degrees below 25 use the estimate
for two copies.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Factors Diagonal Primitive
universe u

def ComponentInput : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J)
      (B : Subgroup J), IsCoatom B → ¬ (Primitive.inside h).range ≤ B → ComponentCost B.index (bits J)

end QIso.Supplement
