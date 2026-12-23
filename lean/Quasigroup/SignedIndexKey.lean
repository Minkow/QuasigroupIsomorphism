import Quasigroup.SignedLastPair

/-! Charge left cosets by a key chosen after left multiplication. The
inversion in right_index is what permits this order of reduction. -/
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

theorem left_index {X : Type*} [Finite X] (D H : Subgroup G) (code : H → X)
    (law : ∀ a b, code a = code b → a.val⁻¹*b.val ∈ D) : D.relIndex H ≤ Nat.card X := by
  let q := fun x : H ⧸ (D.subgroupOf H) => code x.out
  have e : Function.Injective q := by
    intro x y eq
    have m : x.out⁻¹*y.out ∈ D.subgroupOf H := law _ _ eq
    exact (Quotient.out_eq x).symm.trans
      ((QuotientGroup.eq.mpr m).trans (Quotient.out_eq y))
  exact Nat.card_le_card_of_injective q e

theorem right_index {X : Type*} [Finite X] (D H : Subgroup G) (code : H → X)
    (law : ∀ a b, code a = code b → a.val*b.val⁻¹ ∈ D) : D.relIndex H ≤ Nat.card X := by
  refine left_index D H (fun a => code a⁻¹) ?_
  intro a b e
  simpa only [Subgroup.coe_inv,inv_inv] using law a⁻¹ b⁻¹ e

def values (K : Type u) [Field K] (I : Type v) [DecidableEq I]
    [DistribMulAction G (V I K)] (g : G) (i : I) := (col K g pos i,col K g neg i)

omit [Fintype I] in
theorem col_of_values (m : values K I g i = values K I r i) (d : Side) :
    col K g d i = col K r d i := by
  cases d
  · exact congrArg Prod.fst m
  exact congrArg Prod.snd m

theorem Component.by_last (F : Component s I G) (a : g ∈ F.D) (b : r ∈ F.D)
    (m : OutsideFixed K {i} g) (n : OutsideFixed K {i} r) (e : values K I g i = values K I r i) :
    g = r := by
  apply F.same a b
  apply AddMonoidHom.ext
  apply (F.iso g).by_columns (F.iso r)
  intro d j
  rcases eq_or_ne j i with rfl|ne
  · exact col_of_values e d
  exact (m d j ne 1).trans (n d j ne 1).symm


end QIso.Signed
