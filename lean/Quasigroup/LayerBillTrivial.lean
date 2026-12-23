import Quasigroup.LayerBillDigit
import Quasigroup.MatrixCostSuite
import Quasigroup.CallCostMixed

/-! A soluble image uses the coordinate flag of the trivial left action. Charge the scheduled length of that flag, without assuming that the coefficient prime matches any active row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost Module
open Mixed Gluing.Calls
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}


variable [Finite G] [Finite M] [DistribMulAction G M]


variable [Finite D] [IsSolvable D] (h : Actions C D M p N)
    {solve : MatrixSolver.{u,v,w} C M} (f : Maps G C D M)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def plain [Fact p.Prime] (z : Charge solve b) :
    Detail (recordMixed h solve f ok).read b := by
  intro S P w
  let s : Input (groupOf S) := ⟨internal S,internal_all S,
    fun g L => member g.val (L.map (groupOf S).subtype),Sims.member_subtype ok _⟩
  exact replay h z _ s (f.restrict (groupOf S)) P w

theorem rank_limit (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [FiniteDimensional (ZMod p) X] :
    finrank (ZMod p) X ≤ width X := by
  unfold width
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := X),Nat.card_zmod]
  exact Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)

def soluble [pr : Fact p.Prime] (k : ∀ x : M, p • x = 0)
    (cy : Powers (additiveRep G M) N) (sol : IsSolvable (Image G M)) :
    Detail (easy ok k cy sol).read (width M) := by
  letI modp : Module (ZMod p) M := AddCommGroup.zmodModule k
  letI dimp : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have a : Actions (⊥ : Subgroup G) G M p N := by
    refine ⟨?_,k,cy⟩
    intro c d x
    rw [fixed_bot,fixed_bot]
  letI := imageAct G M
  letI : Finite (Image G M) := Finite.of_surjective _ (additiveRep G M).rangeRestrict_surjective
  let s := @trivialMatrix.{u,v,u} M _ ↥(⊥ : Subgroup G) _ _ fixed_bot p pr modp dimp
  have n : finrank (ZMod p) M ≤ width M := @rank_limit p pr M _ modp dimp
  refine plain a.image (no_left G M).image ok (solve := s) ?_
  intro Y _ _ _ R J _ _ _ x π e P w
  exact ⟨⟨s Y R J x π e P w,finrank (ZMod p) M,n⟩,rfl⟩

end QIso.LayerBill

