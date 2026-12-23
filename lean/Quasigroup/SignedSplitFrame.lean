import Quasigroup.SignedPerfect
import Quasigroup.SignedLinearCoordinates
import Quasigroup.SignedUpperFrame

/-! From the root presentation to the ordinary tensor coordinates for
split forms. All ingredients use the same faithful action. -/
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

open Matrix BlockTest
variable {L N : SpecialLinearGroup I K}

namespace Component

theorem exhaustive (top : F.region form C = ⊤) (g : G) : g ∈ F.region form C := by
  rw [top]
  exact Subgroup.mem_top _

theorem faithful (top : F.region form C = ⊤)
    (e : ∀ v : V I K, g • v = r • v) : g = r :=
  F.same (F.sub _ _ (exhaustive top g)) (F.sub _ _ (exhaustive top r)) (AddMonoidHom.ext e)

theorem refinement (top : F.region form C = ⊤) : Frame.Quadratic (I := I) s G := by
  intro sk g x m
  exact (F.quadratic (exhaustive top g) sk x).trans m

end Component

namespace HasRoots
variable (h : HasRoots F true Set.univ)

def frame (size : 1 < Fintype.card I) (top : F.region true Set.univ = ⊤) :
    Frame (I := I) s G where
  faithful := Component.faithful top
  isometry := F.iso
  levi := h.embedSL
  first := fun L => (h.embedded L).first
  left L x := congrArg Prod.snd ((h.embedded L).left x)
  upper := h.upper size

def formCoordinates (size : 2 < Fintype.card I) (top : F.region true Set.univ = ⊤) :
    Ordinary.Coordinates K I G :=
  .split s (h.frame (by omega) top) (Component.refinement top)
    (h.perfect_top (by rwa [Set.ncard_univ,Nat.card_eq_fintype_card]) top)

def coordinates (h₀ : HasRoots F form Set.univ) (size : 2 < Fintype.card I)
    (top : F.region form Set.univ = ⊤) : Ordinary.Coordinates K I G := by
  cases form
  · exact h₀.linearCoordinates top
  exact h₀.formCoordinates size top

end HasRoots

end QIso.Signed
