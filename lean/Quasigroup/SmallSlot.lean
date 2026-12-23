import Quasigroup.TrivialTensor
import Quasigroup.SubgroupCalls
import Quasigroup.DescentCost

/-! The small image case of the tensor recursion. Enumerate the
image of one slot and use the coordinate flag on its kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module
universe u v w t r s
variable {G : Type u} [Group G] {p : ℕ}
  {X : Type v} [AddCommGroup X] [Module (ZMod p) X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [Module (ZMod p) Y] [DistribMulAction G Y]
  {Z : Type t} [AddCommGroup Z] [Module (ZMod p) Z] [DistribMulAction G Z]
  {W : Type r} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]

open Short Schreier
attribute [local instance] diagonal
namespace SmallSlot

abbrev action (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] :=
  DistribMulAction.toAddAut G X

abbrev kernel (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] :=
  (action G X).ker

theorem small (X : Type v) [AddCommGroup X] [DistribMulAction G X] [Finite X]
    (S : List G) (b : ℕ) (cap : Nat.card (action G X).range ≤ b) :
    Small (groupOf S) (kernel G X) b := by
  let ρ := action G X
  letI : Finite (AddAut X) := Finite.of_injective (fun a : AddAut X => (a : X → X))
    (fun _ _ h => AddEquiv.ext (congrFun h))
  refine by_values ρ.rangeRestrict cap ?_
  intro g _ h _ e
  have a : ρ g = ρ h := congrArg Subtype.val e
  rw [MonoidHom.mem_ker,map_mul,map_inv]
  change (ρ h)⁻¹ * ρ g = 1
  rw [a,inv_mul_cancel]

theorem fixes (g : kernel G X) (x : X) : g • x = x := by
  have eq : action G X g.val = 1 := g.property
  exact DFunLike.congr_fun eq x

variable [Fact p.Prime] [FiniteDimensional (ZMod p) X] [Finite Y]
    {M : Type s} [AddCommGroup M] [DistribMulAction G M]
    (R : Section G (X ⊗[ZMod p] Y) M) (P : Patch G M)

def program (v : M) :
    (P.on (kernel G X)).Program v (finrank (ZMod p) X) (Nat.card Y) :=
  row_program fixes (R.restrict (kernel G X)) (P.on _) v

variable {S : List G} {b : ℕ} (D : Patch.Restriction (kernel G X) S b)
    (member : kernel G X → List (kernel G X) → Bool)
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def branches (v : M) : (P.on (kernel G X)).Solution v :=
  (program R P v).compute member ok D.generators D.generates

def solve (w : M) : P.Solution w := D.merge P w (branches R P D member ok)

theorem output [Finite G] (w : M) :
    (solve R P D member ok w).val.number ≤ Nat.log2 (Nat.card (kernel G X)) + (b-1) :=
  D.output P w _ (fun v => Patch.program_size _ (program R P v) _ ok _ D.generates)

variable [Finite G] [Finite X] (S : List G) (gen : groupOf S = ⊤)
    (b : ℕ) (cap : Nat.card (action G X).range ≤ b)

def divide : Patch.Restriction (kernel G X) S b :=
  Patch.buildRestriction _ (fun g => decide (g ∈ kernel G X)) S b
    (fun _ => decide_eq_true_iff) gen (small X S b cap)

def complete (w : M) : P.Solution w :=
  solve R P (divide S gen b cap) (fun g L => decide (g ∈ groupOf L))
    (fun _ _ => decide_eq_true_iff) w

theorem limited (w : M) :
    (complete R P S gen b cap w).val.number ≤ Nat.log2 (Nat.card (kernel G X)) + (b-1) :=
  output R P (divide S gen b cap) _ (fun _ _ => decide_eq_true_iff) w

end SmallSlot
end QIso.Tensor
