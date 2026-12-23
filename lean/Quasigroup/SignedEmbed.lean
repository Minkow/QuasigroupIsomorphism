import Quasigroup.SignedTracks

/-! Lift every determinant-one matrix to an actual word group element
by elementary generation. Its image is faithful on the first half. -/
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

theorem Tracks.elementary (ij : i ≠ j)
    (e : acts (V I K) g = parallel s i j x) : Tracks (move K ij x) g := by
  have a (z : V I K) : g • z = parallel s i j x z := DFunLike.congr_fun e z
  constructor
  · intro z
    rw [a]
    exact pos.vec_matrix s i j x z.1
  intro y
  rw [a]
  exact Prod.ext (pos.vec_matrix s i j x y) (map_zero (neg.shear s i j x))

def liftable (H : Subgroup G) (I : Type v) [Fintype I] [DecidableEq I]
    (K : Type u) [Field K] [DistribMulAction G (V I K)] :
    Subgroup (SpecialLinearGroup I K) where
  carrier := {L | ∃ g ∈ H, Tracks L g}
  one_mem' := ⟨_,H.one_mem,Tracks.one⟩
  mul_mem' := by
    rintro _ _ ⟨g,m,a⟩ ⟨h,n,b⟩
    exact ⟨_,H.mul_mem m n,a.mul b⟩
  inv_mem' := by
    rintro _ ⟨g,m,a⟩
    exact ⟨_,H.inv_mem m,a.inv⟩

namespace HasRoots
variable (h : HasRoots F form Set.univ)
include h

theorem lift_sl (L : SpecialLinearGroup I K) :
    ∃ g ∈ F.D, Tracks L g := by
  have t : liftable F.D I K = ⊤ := by
    apply generated
    intro i j ij x
    obtain ⟨g,m,a⟩ := h.move pos (Set.mem_univ i) (Set.mem_univ j) ij (Set.Subset.refl _) x
    rw [step_pos] at a
    exact ⟨g,F.sub _ _ m,Tracks.elementary ij a⟩
  exact show L ∈ liftable F.D I K by rw [t]; exact Subgroup.mem_top _

def embedSL : SpecialLinearGroup I K →* G where
  toFun L := (h.lift_sl L).choose
  map_one' := (h.lift_sl _).choose_spec.2.unique (F := F) Tracks.one
    (h.lift_sl _).choose_spec.1 F.D.one_mem
  map_mul' L N := (h.lift_sl _).choose_spec.2.unique (F := F)
    ((h.lift_sl L).choose_spec.2.mul (h.lift_sl N).choose_spec.2)
    (h.lift_sl _).choose_spec.1 (F.D.mul_mem (h.lift_sl _).choose_spec.1
      (h.lift_sl _).choose_spec.1)

theorem embedded (L : SpecialLinearGroup I K) : Tracks L (h.embedSL L) :=
  (h.lift_sl L).choose_spec.2

theorem embedded_mem (L : SpecialLinearGroup I K) : h.embedSL L ∈ F.D :=
  (h.lift_sl L).choose_spec.1

theorem embedded_inj : Function.Injective h.embedSL := by
  intro L N e
  exact (h.embedded L).matrix (e.symm ▸ h.embedded N)

end HasRoots

end QIso.Signed
