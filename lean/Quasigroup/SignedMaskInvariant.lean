import Quasigroup.SignedMask

/-! Fixing the omitted pairs pointwise makes the coordinate projection
equivariant for every isometry of the space. -/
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

theorem supported_iff : z ∈ band K (whole C pos) ↔
    ∀ d i, i ∉ C → row d i z = 0 := by
  constructor
  · intro m d i t
    have e : Away (whole C pos) i := fun _ _ n eq => t (eq ▸ (show _ ∈ C from n))
    exact e.zero d ⟨z,m⟩
  intro q
  have eq : mask K C z = z := by
    apply rows
    intro d i
    rw [mask_row]
    split
    · rfl
    exact (q d i ‹i ∉ C›).symm
  rw [←eq]
  exact mask_mem C z

theorem Isometry.inside (h : Isometry s I g) (fixed : OutsideFixed K C g)
    (m : z ∈ band K (whole C pos)) : g • z ∈ band K (whole C pos) := by
  apply supported_iff.mpr
  intro d i t
  rw [h.reads (fixed _ _ t _),supported_iff.mp m d i t]

theorem Isometry.projects (h : Isometry s I g) (fixed : OutsideFixed K C g)
    (z : V I K) : mask K C (g • z) = g • mask K C z := by
  refine by_atoms (fun t => mask K C (g • t) = g • mask K C t) ?_ ?_ ?_ z
  · simp only [smul_zero,map_zero]
  · intro x y u v
    rw [smul_add,map_add,map_add,smul_add,u,v]
  intro d i x
  by_cases m : i ∈ C
  · have t : atom d i x ∈ band K (whole C pos) :=
      (axis (L := whole C pos) (d := d) (i := i) m x).property
    exact (mask_id ⟨_,h.inside fixed t⟩).trans (congrArg (g • ·) (mask_id ⟨_,t⟩).symm)
  rw [fixed _ _ m,mask_atom,if_neg m,smul_zero]

end QIso.Signed
