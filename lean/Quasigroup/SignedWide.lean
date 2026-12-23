import Quasigroup.SignedRefinement
import Quasigroup.SignedSix

/-! No hypothesis on a quadratic refinement is needed in the ambient
group. Restriction and elimination also work within an arbitrary active set. -/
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

variable [Finite K]

theorem HasRoots.wide (h : HasRoots F form J) (non : J.Nonempty)
    (sub : H ≤ F.D) (inc : F.region form J ≤ H)
    (fix : ∀ g ∈ H, OutsideFixed K J g)
    (keep : form = false → ∀ g ∈ H, ∀ d, Preserves K I d g) :
    (F.region form J).relIndex H ≤ Nat.card (V I K)^3 := by
  obtain ⟨j,hj⟩ := non
  let B := H ⊓ refining s I G
  have a : F.region form J ≤ B := le_inf inc F.inside
  have b : B ≤ H := inf_le_left
  have k := h.residual hj (b.trans sub) (fun g m =>
    ⟨⟨fun t => keep t g m.1,m.2⟩,fix g m.1⟩)
  rw [←relIndex_mul_relIndex _ _ _ a b,pow_succ]
  exact Nat.mul_le_mul k (F.refinement_index H)

theorem HasRoots.wide_factor (h : HasRoots F form Set.univ) (room : 0 < Fintype.card I)
    (keep : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g) :
    (F.region form Set.univ).relIndex F.D ≤ Nat.card (V I K)^3 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp room
  exact h.wide Set.univ_nonempty le_rfl (F.sub _ _)
    (fun _ _ _ _ out => (out trivial).elim) keep

theorem HasRoots.wide_cut (h : HasRoots F form Set.univ) (P : Fin 6 ↪ I)
    (room : 7 ≤ Fintype.card I)
    (keep : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g) :
    (F.region form (remaining P)).relIndex F.D ≤ Nat.card (V I K)^17 := by
  have a := F.restrict (form := form) (Set.subset_univ (remaining P))
  rw [←relIndex_mul_relIndex _ _ _ a (F.sub _ _),show 17 = 14 + 3 from rfl,pow_add]
  exact Nat.mul_le_mul (six_index P h room) (h.wide_factor (by omega) keep)

end QIso.Signed
