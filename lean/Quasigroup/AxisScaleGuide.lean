import Quasigroup.AxisScalePrepared
import Quasigroup.LayerBillScreen

/-! The charge is attached to the solver for the marked menu. A different-characteristic probe changes the screen, but leaves every surviving active call unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open PrimeCuts Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift AxisProduct Short
universe u w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {d z B p : ℕ} {pn : ι → ℕ}
    [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Design π pn (B*d^2) (allowance B z))
    (large : 256*(allowance B z+1)^3 < B*d^2) [Fact p.Prime]
    {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 19900
set_option synthInstance.maxHeartbeats 432000

open AxisScreen AxisHold AxisPlace

open CallCost

structure Paid {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    (σ : G →* Equiv.Perm I) (p d a h bill unitCost : ℕ) extends Packed σ p d a h where
  charge : Guide plan bill
  detail : LayerBill.Read charge unitCost

variable {m n j c : ℕ} (T : Geometry v large p m n)
    (facts : Problem.ClassicalFacts.{u,u,u} c) (track : Problem.Track.{u,w} p m G)
    (pos : 0 < j) (size : N ≤ 2^j) (hp : p ≤ 2^j) (index : n ≤ 2^(28*j))

def marked :
    Guide (AxisWitness.prepared v large σ ok bound (T.active v large facts track σ bound))
      (2^(112*j)) := by
    unfold AxisWitness.prepared
    apply byMenu _ σ ok bound pos size hp
    letI := Adic.perm σ (ZMod p)
    intro W _ _ _ S tor zz off _
    have e (i : ι) := intrinsic v.chart.full v.chart.central_perfect v.chart.onto_roof
      (additiveRep G W) (v.chart.axis_perfect i)
    exact CallCost.full v (fun i r => (e i).mp (off i r)) large zz T facts track σ bound S
      pos size hp index

def priced (u : Window d z B) (width : ∀ i, pn i ≤ 2^(2*z)) (fit : z*m ≤ j) :
    Paid σ p d (B*d^2) (losses z) (2^(112*j)) (2^(22*j)) where
  toPacked := prepare v large σ ok bound u width (T.active v large facts track σ bound)
  charge := marked v large σ ok bound T facts track pos size hp index
  detail := by
    unfold marked
    apply LayerBill.menu
    letI := Adic.perm σ (ZMod p)
    intro W _ _ _ S tor zz off act
    have e (i : ι) := intrinsic v.chart.full v.chart.central_perfect v.chart.onto_roof
      (additiveRep G W) (v.chart.axis_perfect i)
    have space : MatrixCost.Room p m j := by
      obtain ⟨i,_⟩ := act
      have h : p ≤ 2^(2*z) := i.property.symm.trans_le (width i.val)
      have g : m ≤ j := (Nat.le_mul_of_pos_left _ u.positive).trans fit
      refine ⟨pos,by omega,(Nat.pow_le_pow_left h _).trans ?_⟩
      rw [←pow_mul,Nat.mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ fit)
    intro L P w
    exact LayerBill.inside v (fun i r => (e i).mp (off i r)) large zz T facts track σ
      bound S space size hp L P w

end QIso.AxisScale

