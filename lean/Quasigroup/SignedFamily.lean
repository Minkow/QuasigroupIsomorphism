import Quasigroup.SignedCover
import Quasigroup.MarkerCover

/-! The two concrete groups and their two elementary markers give all
fields of the flag constructor. The unit cost charges two vectors per factor. -/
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

namespace HasRoots
variable (h : HasRoots F form C) (E : Reserve C J i j)

variable [Finite K] (p : ℕ) [Fact p.Prime] [Module (ZMod p) K] {cost : ℕ}

def family (rest : ∀ g ∈ H, Anchored K i j g) (cap : Nat.card (V I K)^2 ≤ cost) :
    Cover p cost H (F.region form J) (F.region form {i,j}) where
  I := Side
  U := h.shearGroup E
  a := h.tag E
  spans := h.cover E
  small := h.tag_mem E
  mark d := F.mark p (h.in_factor E d) (h.tag_eq E d) E.separate rest
  cap d := (F.cost d E.separate (h.tag E d)).trans cap

def inner (cap : Nat.card (V I K)^2 ≤ cost) :
    Cover p cost (F.region form J) (F.region form J) (F.region form {i,j}) :=
  h.family E p (E.anchor (F := F) (form := form)) cap


end HasRoots

end QIso.Signed
