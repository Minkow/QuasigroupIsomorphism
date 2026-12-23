import Quasigroup.MatrixCostBill
import Quasigroup.CallCostDigit

/-! Follow the exact charge of an already recorded layer. A missing coset creates no request, and a surviving one uses the same representative, subgroup, patch and target as the original recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1830000

def Detail (s : Task G M b) (c : ℕ) :=
  ∀ (S : List G) (P : Patch (groupOf S) M) (w : M), Bill (s S P w).2.val c

def once (r : Result A n) (f : At A B b) (fee : ∀ u S h, Bill (f u S h).2.val c) :
    Bill (CallCost.bill r f).sum c := by
  rcases r with ⟨_|⟨u,S⟩,ok,sz,t,l,full⟩
  · exact Bill.empty _ _
  simp only [CallCost.bill,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact fee _ _ _

variable {D E : AddSubgroup M} (h : InvariantUnder G D) (k : InvariantUnder G E)
    (P : Patch G M) (w : M)
    (f : letI := Section.layerAct h k; Task G (Section.Layer D E) b)
    (r : Record A n b) (prev : ∀ g, A g → P.error g - w ∈ E)

def step (start : Bill r.charges.sum c) (fee : letI := Section.layerAct h k; Detail f c) :
    Bill (digit h k P w f r prev).charges.sum c := by
  letI := Section.layerAct h k
  simp only [digit,Record.once,List.sum_append]
  refine start.add (once r.result _ ?_)
  intro u S ok
  have a (x : groupOf S) : P.error (u*x.val) - w ∈ E :=
    prev _ ((ok _).mpr (by rw [inv_mul_cancel_left]; exact x.property))
  exact fee S (localized h k P w u S a) (project D E (target k P w u S a))

end QIso.LayerBill

