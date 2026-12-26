import Quasigroup.WittExistence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Room for a regular summand in a perpendicular space

The first variable can be twisted. Dimension is compared through an
actual bijection of finite sets with the linear annihilator. No linearity
of the map into the dual is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Sesqui
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (B : Form K V) (U : Submodule K V)

def perp : Submodule K V where
  carrier := {x | ∀ y ∈ U, B x y = 0}
  zero_mem' := fun _ _ => B.zero_left _
  add_mem' {x y} hx hy z hz := by rw [B.add_left,hx z hz,hy z hz,add_zero]
  smul_mem' c x hx y hy := by rw [B.scale_left,hx y hy,mul_zero]

theorem mem_perp {x : V} : x ∈ perp B U ↔ ∀ y ∈ U, B x y = 0 := Iff.rfl

variable [Finite V]

theorem represents : Function.Surjective B.right := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let e : Dual K V ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have inj : Function.Injective B.right := by
    intro x y h
    exact sub_eq_zero.mp (B.reg _ fun z => by
      rw [B.sub_left,sub_eq_zero]
      exact DFunLike.congr_fun h z)
  intro f
  obtain ⟨x,h⟩ := Finite.surjective_of_injective (e.injective.comp inj) (e f)
  exact ⟨x,e.injective h⟩

theorem double_perp : perp B (perp B U) ≤ U := by
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro φ h
  obtain ⟨y,rfl⟩ := represents B φ
  exact B.flip_zero (hx y ((U.mem_dualAnnihilator _).mp h))

theorem codimension [Finite K] :
    finrank K U + finrank K (perp B U) = finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let f (x : perp B U) : U.dualAnnihilator :=
    ⟨_,(U.mem_dualAnnihilator (B.right x.val)).mpr x.property⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (sub_eq_zero.mp (B.reg _ fun z => by
      rw [B.sub_left,sub_eq_zero]
      exact DFunLike.congr_fun (congrArg Subtype.val h) z))
  have hs : Function.Surjective f := by
    rintro ⟨φ,h⟩
    obtain ⟨y,rfl⟩ := represents B φ
    exact ⟨⟨y,(U.mem_dualAnnihilator _).mp h⟩,rfl⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := perp B U),
    Module.natCard_eq_pow_finrank (K := K) (V := U.dualAnnihilator)] at e
  rw [Nat.pow_right_injective (Finite.one_lt_card (α := K)) e]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq U

def Regular (B : Form K V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0

theorem regular_part [Finite K] :
    ∃ W : Submodule K V, W ≤ perp B U ∧ Regular B W ∧
      finrank K V ≤ finrank K U + finrank K (perp B U ⊓ U : Submodule K V) + finrank K W := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let D := perp B U
  let R := D ⊓ U
  obtain ⟨C,hC⟩ := R.exists_isCompl
  let W := D ⊓ C
  have split : D ≤ R ⊔ W := by
    intro x hx
    obtain ⟨r,hr,c,hc,eq⟩ := Submodule.mem_sup.mp
      (show x ∈ R ⊔ C by rw [hC.sup_eq_top]; trivial)
    have m : c ∈ D := by
      have z := D.sub_mem (show r+c ∈ D from eq.symm ▸ hx) hr.1
      rwa [add_sub_cancel_left] at z
    exact Submodule.mem_sup.mpr ⟨r,hr,c,⟨m,hc⟩,eq⟩
  refine ⟨W,inf_le_left,?_,?_⟩
  · intro x hx t
    have m : x ∈ perp B D := by
      intro y hy
      obtain ⟨r,hr,w,hw,rfl⟩ := Submodule.mem_sup.mp (split hy)
      rw [B.add,(mem_perp B U).mp hx.1 _ hr.2,t w hw,zero_add]
    exact Submodule.disjoint_def.mp hC.disjoint x ⟨hx.1,double_perp B U m⟩ hx.2
  have l := (Submodule.finrank_mono split).trans
    (Submodule.finrank_add_le_finrank_add_finrank R W)
  have d : finrank K U + finrank K D = finrank K V := codimension B U
  change finrank K V ≤ finrank K U + finrank K R + finrank K W
  omega

/-- A singular vector that pairs nontrivially inside U forces two
independent directions modulo the radical of U. -/
theorem radical_bound {x y : V} (m : x ∈ U) (n : y ∈ U)
    (s : B x x = 0) (h : B x y ≠ 0) :
    finrank K (perp B U ⊓ U : Submodule K V) + 2 ≤ finrank K U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let R := perp B U ⊓ U
  let D := U ⊓ LinearMap.ker (B.right x)
  have l : R < D := by
    refine lt_of_le_not_ge (fun _ a => ⟨a.2,B.flip_zero (a.1 x m)⟩) ?_
    intro e
    exact h ((e (show x ∈ D from ⟨m,s⟩)).1 _ n)
  have k : D < U := lt_of_le_not_ge inf_le_left (fun e => h (e n).2)
  have a := Submodule.finrank_lt_finrank_of_lt l
  have b := Submodule.finrank_lt_finrank_of_lt k
  change finrank K R + 2 ≤ _
  omega

end QIso.Supplement.Isometry
