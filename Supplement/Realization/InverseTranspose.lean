import Supplement.Realization.Spanning
import Supplement.AutomorphismGenerators

/-!
# Separating inverse transpose from a semilinear map on covectors

The graph generator in the required set uses linear coordinates.
We first construct this generator on the quotient, then compose
with a direct semilinear action to obtain the prescribed map.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
open Subgroup

def transportSpecial (C : Coordinates K V K W) : Special K V ≃* Special K W :=
  have t : (Special K V).map C.matrices = Special K W := by
    rw [Special,Subgroup.map_commutator,Subgroup.map_top_of_surjective C.matrices C.move_surjective]
  let f := (C.matrices.comp (Special K V).subtype).codRestrict (Special K W)
    (fun g => t ▸ (Subgroup.mem_map_of_mem C.matrices g.property))
  MulEquiv.ofBijective f (by
    constructor
    · intro a b e
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      apply C.e.injective
      rw [←C.move_apply,←C.move_apply]
      exact DFunLike.congr_fun (congrArg Subtype.val e) _
    intro g
    obtain ⟨x,m,e⟩ := t.ge g.property
    exact ⟨⟨x,m⟩,Subtype.ext e⟩)

abbrev LinearAut (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  MulAut (Special K V ⧸ center (Special K V))

abbrev linearGenerators (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  matrixGenerators (⊤ : Subgroup (V ≃ₗ[K] V)) .linear

theorem ambient_eq {T : Subgroup (V ≃ₗ[K] V)} (h : Separates T) {a b : T}
    (t : (QuotientGroup.mk a : T ⧸ center T) = QuotientGroup.mk b) :
    (QuotientGroup.mk a.val : (V ≃ₗ[K] V) ⧸ center (V ≃ₗ[K] V)) = QuotientGroup.mk b.val := by
  obtain ⟨c,k⟩ := (h.quotient_iff a b).mp t
  rw [QuotientGroup.eq_iff_div_mem,div_eq_mul_inv]
  have e (x : V) : (a.val*b.val⁻¹) x = c • x := by
    change a.val (b.val.symm x) = _
    rw [k,b.val.apply_symm_apply]
  apply mem_center_iff.mpr
  intro g
  apply LinearEquiv.ext
  intro x
  change g ((a.val*b.val⁻¹) x) = (a.val*b.val⁻¹) (g x)
  rw [e,e,map_smul]

variable [Finite V] (b : Dual K V ≃ₗ[K] V)

def transposeLift : Special K V ≃* Special K V :=
  (contraSpecial K V).trans (transportSpecial (Coordinates.ofLinear b))

def inverseTranspose : LinearAut K V := centralQuotient (transposeLift b)

theorem transpose_matrix (g : Special K V) :
    (transposeLift b g).val = (Coordinates.ofLinear b).move (contragredient (Special K V).subtype g) :=
  rfl

theorem transpose_generator (hi : 35 < finrank K V) : inverseTranspose b ∈ linearGenerators K V := by
  refine Or.inr ⟨rfl,b,?_⟩
  intro g h e
  rw [←transpose_matrix]
  exact ambient_eq (linear_separated hi) (a := transposeLift b g) (b := h) e

theorem split_move (C : Coordinates K (Dual K V) K V) (g : Special K V) :
    ((Coordinates.ofLinear b.symm).trans C).move (transposeLift b g).val =
      C.move (contragredient (Special K V).subtype g) := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := C.e.surjective y
  let L := (Coordinates.ofLinear b.symm).trans C
  have e (v : Dual K V) : L.e (b v) = C.e v := congrArg C.e (b.symm_apply_apply v)
  have t := (Coordinates.ofLinear b).move_apply (contragredient (Special K V).subtype g) x
  change (transposeLift b g).val (b x) = b _ at t
  rw [←e,L.move_apply,t,e,e,C.move_apply]

theorem dual_generated (hi : 35 < finrank K V) (β : LinearAut K V)
    (C : Coordinates K (Dual K V) K V) (ind : Induces (contragredient (Special K V).subtype) C β) :
    β ∈ Subgroup.closure (linearGenerators K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let b := LinearEquiv.ofFinrankEq (Dual K V) V Subspace.dual_finrank_eq
  let δ := inverseTranspose b
  have m : β*δ⁻¹ ∈ linearGenerators K V := by
    refine Or.inl ⟨(Coordinates.ofLinear b.symm).trans C,?_⟩
    intro a t e
    obtain ⟨g,rfl⟩ := (transposeLift b).surjective a
    have w : (δ⁻¹) (QuotientGroup.mk (transposeLift b g)) = QuotientGroup.mk g :=
      δ.symm_apply_apply (QuotientGroup.mk g)
    change β ((δ⁻¹) _) = _ at e
    rw [w] at e
    rw [show (Special K V).subtype (transposeLift b g) = (transposeLift b g).val from rfl,split_move]
    exact ind g t e
  have k := (Subgroup.closure (linearGenerators K V)).mul_mem (Subgroup.subset_closure m)
    (Subgroup.subset_closure (transpose_generator b hi))
  exact (inv_mul_cancel_right β δ) ▸ k

end QIso.Supplement.Realization
