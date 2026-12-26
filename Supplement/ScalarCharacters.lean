import Supplement.FrameSize
import Supplement.CentralLift

/-!
# Scalar commutators of projective lifts

For each element of the linear kernel centralizing a projective subgroup,
its commutators with the full preimage give a character of that subgroup.
In particular, the centralizer lifts without loss for a perfect subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Separation
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F}

structure Projection (A : Frame P K) (f : P →* F) : Prop where
  onto : Function.Surjective f
  kernel : f.ker = A.Z

namespace Projection
variable (B : Projection A f) {S : Subgroup F} {y : P}
include B

theorem surj (S : Subgroup F) : Function.Surjective (f.subgroupComap S) := by
  intro s
  obtain ⟨x,h⟩ := B.onto s.val
  exact ⟨⟨x,mem_comap.mpr (h.symm ▸ s.property)⟩,Subtype.ext h⟩

theorem nonscalar (nz : S ≠ ⊥) : ¬ S.comap f ≤ A.Z := by
  intro h
  rw [←B.kernel,←Subgroup.map_eq_bot_iff,map_comap_eq_self_of_surjective B.onto] at h
  exact nz h

theorem in_scalars {x : P} (e : f x = 1) : x ∈ A.Z := by
  rw [←B.kernel]
  exact e

theorem central (sub : S.comap f ≤ A.H) :
    (f.subgroupComap S).ker ≤ center (S.comap f) := by
  intro x h
  have z := B.in_scalars (x := x.val) (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
  exact mem_center_iff.mpr fun y => Subtype.ext
    (mem_centralizer_iff.mp z.2 y.val (sub y.property))

theorem twist_exists (cent : ∀ s ∈ S, f y * s = s * f y)
    (x : S.comap f) : ∃ c : K, ∀ v, y.val (x.val.val v) = c • x.val.val (y.val v) := by
  have z : f (y * x.val * (x.val * y)⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,map_mul,cent _ x.property,mul_inv_cancel]
  obtain ⟨c,hc⟩ := A.scalar_of_Z (B.in_scalars z)
  refine ⟨c,fun v => ?_⟩
  have e := hc ((x.val * y).val v)
  change ((y * x.val * (x.val * y)⁻¹) * (x.val * y)).val v = _ at e
  rw [inv_mul_cancel_right] at e
  exact e

variable [Nontrivial V]

theorem character (sub : S.comap f ≤ A.H) (hy : y ∈ A.H)
    (cent : ∀ s ∈ S, f y * s = s * f y) :
    ∃ χ : S →* K, ∀ x : S.comap f, ∀ v,
      y.val (x.val.val v) = χ (f.subgroupComap S x) • x.val.val (y.val v) := by
  choose c hc using B.twist_exists cent
  have unique (x : S.comap f) (d : K)
      (h : ∀ v, y.val (x.val.val v) = d • x.val.val (y.val v)) : c x = d := by
    obtain ⟨w,hw⟩ := exists_ne (0 : V)
    obtain ⟨v,hv⟩ := (x.val * y).val.surjective w
    change x.val.val (y.val v) = w at hv
    apply smul_left_injective K hw
    change c x • w = d • w
    rw [←hv,←hc,←h]
  let rho : S.comap f →* K := {
    toFun := c
    map_one' := unique 1 1 (fun _ => (one_smul K _).symm)
    map_mul' := fun x t => unique (x*t) _ fun v => by
      change y.val (x.val.val (t.val.val v)) = (c x*c t) • x.val.val (t.val.val (y.val v))
      rw [hc,hc,A.linear (sub x.property),mul_smul] }
  let π := f.subgroupComap S
  have ker : π.ker ≤ rho.toHomUnits.ker := by
    intro x h
    have z := B.in_scalars (x := x.val) (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply unique x 1
    intro v
    rw [one_smul]
    exact DFunLike.congr_fun
      (congrArg Subtype.val (mem_centralizer_iff.mp z.2 y hy)) v
  let r := Function.surjInv (B.surj S)
  let t := Function.rightInverse_surjInv (B.surj S)
  let χ := π.liftOfRightInverse r t ⟨rho.toHomUnits,ker⟩
  refine ⟨(Units.coeHom K).comp χ,fun x v => ?_⟩
  have h : χ (π x) = rho.toHomUnits x :=
    π.liftOfRightInverse_comp_apply r t ⟨rho.toHomUnits,ker⟩ x
  change _ = (χ (π x)).val • _
  rw [h]
  exact hc x v

omit B [Nontrivial V] in
theorem trivial_character (pf : Perfect (⊤ : Subgroup S)) (χ : S →* K) (s : S) :
    χ s = 1 := by
  have k : (⊤ : Subgroup S) ≤ χ.toHomUnits.ker := by
    rw [←show ⁅(⊤ : Subgroup S),⊤⁆ = ⊤ from pf]
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  exact congrArg Units.val (MonoidHom.mem_ker.mp (k (mem_top s)))

theorem lift_commute (sub : S.comap f ≤ A.H) (hy : y ∈ A.H)
    (pf : Perfect (⊤ : Subgroup S)) (cent : ∀ s ∈ S, f y * s = s * f y) :
    ∀ x ∈ S.comap f, y*x = x*y := by
  obtain ⟨χ,h⟩ := B.character sub hy cent
  intro x hx
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  have e := h ⟨x,hx⟩ v
  rwa [trivial_character pf,one_smul] at e

end Projection
end QIso.Supplement.Matrix.Frame
