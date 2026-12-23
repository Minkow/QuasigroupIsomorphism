import Quasigroup.AxisScaleGuide

/-! Lift through a tested subgroup. The ledger acquires the index factor while the coverage exponent stays fixed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Short AxisScreen CallCost
universe u v w
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {p d a h b k e : ℕ} {σ : G →* Equiv.Perm I}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17900
set_option synthInstance.maxHeartbeats 272000

def lift {H : Subgroup G} {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    (lim : H.index ≤ k) (r : Paid (σ.comp H.subtype) p d a h b e) :
    Paid σ p d a h (k*b) e := by
  let q : Adic.Restriction σ p a k := ⟨H,test,hit,lim,r.plan⟩
  refine ⟨⟨q.openUp ok,?_⟩,liftGuide ok q r.charge,LayerBill.lifted ok q r.charge r.detail⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (r.cov t ht).map H.subtype

end QIso.AxisScale

