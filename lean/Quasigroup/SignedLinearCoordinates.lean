import Quasigroup.SignedEmbed
import Quasigroup.OrdinaryCoordinates

/-! In linear type the region has no extra generators beyond the
embedded special linear group, including over the binary field. -/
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

namespace HasRoots
variable (h : HasRoots F false Set.univ)
include h

theorem basic_mem (ij : i ≠ j) (e : acts (V I K) g = parallel s i j x)
    (m : g ∈ F.D) : g ∈ h.embedSL.range :=
  ⟨BlockTest.move K ij x,(h.embedded _).unique (F := F) (Tracks.elementary ij e) (h.embedded_mem _) m⟩

theorem linear_range : F.region false Set.univ ≤ h.embedSL.range := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨m,d,e,i,j,x,q,_,_,ij,t⟩
  have eq : e = opp d := q.resolve_left (by decide)
  subst e
  have u : acts (V I K) g = step s d i j (weight s (opp d) x) := by
    rw [step,weight_invol,t]
  cases d
  · rw [step_pos] at u
    exact h.basic_mem ij u m
  rw [step_neg] at u
  exact h.basic_mem ij.symm u m

def slEquiv (top : F.region false Set.univ = ⊤) : SpecialLinearGroup I K ≃* G :=
  MulEquiv.ofBijective h.embedSL ⟨h.embedded_inj,fun g =>
    h.linear_range (show g ∈ F.region false Set.univ by rw [top]; exact Subgroup.mem_top _)⟩

def linearCoordinates (top : F.region false Set.univ = ⊤) : Ordinary.Coordinates K I G :=
  .linear (h.slEquiv top)

end HasRoots

end QIso.Signed
