import Quasigroup.SignedReturn
import Quasigroup.SignedSplitFrame
import Quasigroup.SignedSix

/-! The actual retained group in the detection theorem has ordinary
coordinates on the reduced vector space. Six plus nine indices suffice. -/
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

namespace Component
variable (F : Component s I G) (form : Bool) (C : Set I)

theorem off (g : F.region form C) : OutsideFixed K C g.val := F.outside g.property

def reduced : DistribMulAction (F.region form C) (V C K) :=
  reducedAction F (F.off form C)

def active :
    letI := F.reduced form C
    Component s C (F.region form C) :=
  letI := F.reduced form C
  F.retain (F.off form C)

theorem active_total :
    letI := F.reduced form C
    (F.active form C).region form Set.univ = ⊤ := by
  letI := F.reduced form C
  exact (F.retained (F.off form C) form le_rfl).trans (Subgroup.subgroupOf_self _)

theorem active_pad (g : F.region form C) (z : V C K) :
    letI := F.reduced form C
    pad K C (g • z) = g.val • pad K C z := pad_act F (F.off form C) g z

end Component

theorem HasRoots.active (h : HasRoots F form C) :
    letI := F.reduced form C
    HasRoots (F.active form C) form Set.univ := h.retain le_rfl (F.off form C)

omit [DecidableEq I] in
theorem nine (P : Fin 6 ↪ I) (size : 15 ≤ Fintype.card I) :
    9 ≤ Fintype.card (remaining P) := by
  have e := size_remaining P
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at e
  omega

def HasRoots.activeCoordinates (h : HasRoots F form C) (size : 2 < Fintype.card C) :
    Ordinary.Coordinates K C (F.region form C) :=
  letI := F.reduced form C
  h.active.coordinates size (F.active_total _ _)

def HasRoots.ordinary (h : HasRoots F form Set.univ)
    (P : Fin 6 ↪ I) (size : 15 ≤ Fintype.card I) :
    Ordinary.Coordinates K (remaining P) (F.region form (remaining P)) :=
  (h.restrict (Set.subset_univ _)).activeCoordinates
    (lt_of_lt_of_le (by decide : 2 < 9) (nine P size))

end QIso.Signed
