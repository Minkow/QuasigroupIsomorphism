import Quasigroup.SignedIndexKey

/-! Multiply the two relative indices across commuting groups. No
choice of complementary factors or trivial-intersection condition is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

open Subgroup
variable {A Q : Subgroup G} (comm : ∀ a ∈ A, ∀ b ∈ Q, a*b = b*a)

def combine : A × Q →* G where
  toFun g := g.1.val*g.2.val
  map_one' := one_mul _
  map_mul' x y := by
    change x.1.val*y.1.val*(x.2.val*y.2.val) = _
    rw [←mul_assoc, mul_assoc x.1.val,comm _ y.1.property _ x.2.property,←mul_assoc,mul_assoc]

include comm

theorem combine_onto (z : ↥(A ⊔ Q)) : ∃ p, combine comm p = z.val := by
  have e : A ⊔ Q ≤ (combine comm).range := by
    apply sup_le
    · exact fun x m => ⟨(⟨x,m⟩,1),mul_one x⟩
    exact fun y m => ⟨(1,⟨y,m⟩),one_mul y⟩
  exact e z.property

theorem join_index [Finite G] (D H : Subgroup G) :
    (D ⊔ H).relIndex (A ⊔ Q) ≤ D.relIndex A * H.relIndex Q := by
  choose f hf using combine_onto comm
  let X := A ⧸ (D.subgroupOf A)
  let Y := Q ⧸ (H.subgroupOf Q)
  let tag := fun z : ↥(A ⊔ Q) => ((↑(f z).1 : X),(↑(f z).2 : Y))
  suffices e : (D ⊔ H).relIndex (A ⊔ Q) ≤ Nat.card (X × Y) by
    rw [Nat.card_prod] at e
    exact e
  refine left_index _ _ tag ?_
  intro a b m
  have x : (f a).1⁻¹*(f b).1 ∈ D.subgroupOf A := QuotientGroup.eq.mp (congrArg Prod.fst m)
  have y : (f a).2⁻¹*(f b).2 ∈ H.subgroupOf Q := QuotientGroup.eq.mp (congrArg Prod.snd m)
  rw [←hf a,←hf b,←map_inv,←map_mul]
  exact (D ⊔ H).mul_mem ((show D ≤ D ⊔ H from le_sup_left) x)
    ((show H ≤ D ⊔ H from le_sup_right) y)


end QIso.Signed
