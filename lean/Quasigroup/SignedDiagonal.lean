import Quasigroup.SignedTraceWord
import Quasigroup.SignedReserve

/-! Once the main row has coefficient one, one paired commutator
clears the residual opposite entry and fixes the partner vector. -/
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

def Locks (K : Type u) [Field K] [DistribMulAction G (V I K)] (d : Side) (i : I) (g : G) :=
  g • atom (opp d) i (1:K) = atom (opp d) i 1

omit [Fintype I] in
theorem Locks.mul (h : Locks K d i g) (u : Locks K d i r) : Locks K d i (g*r) := by
  unfold Locks at *
  rw [mul_smul,u,h]

omit [Fintype I] in
theorem Locks.inv (h : Locks K d i g) : Locks K d i g⁻¹ := inv_smul_eq_iff.mpr (Eq.symm h)

theorem HasRoots.diag (h : HasRoots F form J) (on : form = true)
    (hi : i ∈ J) (hj : j ∈ J) (ij : i ≠ j) (d : Side) (x : K) :
    ∃ g ∈ F.region form J, Locks K d i g ∧ ∀ z : V I K,
      g • z = z + atom (opp d) i ((x+mate s (opp d) x) * row d i z) := by
  obtain ⟨a,p,t⟩ := h.move d hj hi ij.symm (Set.Subset.refl J) 1
  obtain ⟨b,q,u⟩ := h.paired on (opp d) hi hj ij x
  have e (z : V I K) : a • z = step s d j i 1 z := DFunLike.congr_fun t z
  have f (z : V I K) : b • z = pair s (opp d) i j x z := DFunLike.congr_fun u z
  have ka : Locks K d i a := (e _).trans (step_anchor s d ij _ _)
  have kb : Locks K d i b := (f _).trans (pair_fixed ..)
  let U := F.region form J
  refine ⟨(a*b)⁻¹*(b*a),U.mul_mem (U.inv_mem (U.mul_mem p q)) (U.mul_mem q p),
    (ka.mul kb).inv.mul (kb.mul ka),?_⟩
  intro z
  rw [mul_smul,inv_smul_eq_iff,mul_smul,mul_smul,e,f,f,e,map_add,pair_fixed,map_add,
    step_anchor _ _ ij]
  exact trace_word s d ij x z


end QIso.Signed
