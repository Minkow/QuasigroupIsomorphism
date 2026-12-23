import Quasigroup.TwinProjectiveCore
import Quasigroup.TwinCoreAction

/-! Equal inverse images of the centers determine the projective identification. Perfection of the joint domain removes the scalar discrepancy without any joint faithfulness assumption. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

variable {f : G →* A} {g : G →* B}
  (a : Function.Surjective f) (b : Function.Surjective g)
  (same : (center A).comap f = (center B).comap g)

include a b same in
theorem identify : ∃ α : (A ⧸ center A) ≃* (B ⧸ center B),
    ∀ x, α (QuotientGroup.mk (f x)) = QuotientGroup.mk (g x) := by
  have e : (Pair.shadow f).ker = (Pair.shadow g).ker := by
    ext x
    change (QuotientGroup.mk (f x) : A ⧸ center A) = 1 ↔ (QuotientGroup.mk (g x) : B ⧸ center B) = 1
    rw [QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]
    exact SetLike.ext_iff.mp same x
  let U := QuotientGroup.quotientKerEquivOfSurjective (Pair.shadow f) (Pair.shadow_onto a)
  let V := QuotientGroup.quotientKerEquivOfSurjective (Pair.shadow g) (Pair.shadow_onto b)
  refine ⟨U.symm.trans ((QuotientGroup.quotientMulEquivOfEq e).trans V),fun x => ?_⟩
  have h : U.symm (QuotientGroup.mk (f x)) = QuotientGroup.mk x :=
    U.symm_apply_apply (QuotientGroup.mk x)
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,h,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

variable (f g) (ρ : A →* AddAut X) (σ : B →* AddAut Y)

def Linear := ∃ e : X ≃+ Y, ∀ x y, e (ρ (f x) y) = σ (g x) (e y)

def Match (p : ℕ) := Linear f g ρ σ ∨ Linear f g (dualAction p ρ) σ

theorem lift (perf : ⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ = ⊤)
    {α : (A ⧸ center A) ≃* (B ⧸ center B)}
    (u : ∀ x, α (QuotientGroup.mk (f x)) = QuotientGroup.mk (g x))
    (ab : commutative σ) (proj : Projective ρ σ α) :
    Linear f g ρ σ := by
  obtain ⟨e,t⟩ := proj
  let F := (across e ρ).comp f
  let H := σ.comp g
  have m (x : G) : commuteOn σ ((H x)⁻¹ * F x) := t _ _ (u x)
  have c (x y : G) : Commute ((H x)⁻¹ * F x) (H y) := m x (g y)
  have d := Discrepancy.vanish F H c (fun x y => ab _ _ (m x) (m y))
  rw [perf] at d
  refine ⟨e,fun x y => ?_⟩
  have s : (H x)⁻¹ * F x = 1 := MonoidHom.mem_ker.mp (d (mem_top x))
  have z := DFunLike.congr_fun (inv_mul_eq_one.mp s) (e y)
  change σ (g x) (e y) = e (ρ (f x) (e.symm (e y))) at z
  rw [e.symm_apply_apply] at z
  exact z.symm

end QIso.Alignment

