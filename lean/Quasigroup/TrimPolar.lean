import Quasigroup.HyperbolicSigned
import Quasigroup.SignedWide

/-! A bound for passing from the full polarization group to the elementary group, including an unmarked alternating form in characteristic two. The signed elimination already pays for the quadratic refinement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

theorem finite_aut {X : Type v} [AddCommGroup X] [Module K X] [Finite X] :
    Finite (X ≃ₗ[K] X) :=
  Finite.of_injective (fun f : X ≃ₗ[K] X => (f : X → X))
    (fun _ _ e => LinearEquiv.ext (congrFun e))

def polar (s : Shape K) (I : Type v) [Fintype I] : Subgroup (Aut I K) where
  carrier := {g | ∀ x y, s.form (g x) (g y) = s.form x y}
  one_mem' _ _ := rfl
  mul_mem' {a b} m n x y := (m (b x) (b y)).trans (n x y)
  inv_mem' {a} m x y := by
    simpa only [LinearEquiv.apply_symm_apply] using (m (a.symm x) (a.symm y)).symm

theorem inside (s : Shape K) (I : Type v) [Fintype I] :
    elementaryGroup s I ≤ polar s I := fun _ m => (safe m).form

def group (s : Shape K) (I : Type v) [Fintype I] : Signed.Component s I (polar s I) where
  D := ⊤
  normal := inferInstance
  inj _ _ t := Subtype.ext (LinearEquiv.ext t)
  iso g := g.property

variable [DecidableEq I]

theorem roots (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    Signed.HasRoots (group s I) true Set.univ := by
  intro d e _ i _ j _ ij t
  exact ⟨⟨_,inside _ _ (signed_mem s d e ij t)⟩,mem_top _,AddMonoidHom.ext fun _ => rfl⟩

theorem region (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    (group s I).region true Set.univ ≤ (elementaryGroup s I).subgroupOf (polar s I) := by
  apply (closure_le _).mpr
  rintro g ⟨_,d,e,i,j,t,_,_,_,ij,a⟩
  have m : g.val = Signed.moveAut s d e ij t := LinearEquiv.ext (fun x => DFunLike.congr_fun a x)
  exact (show g.val ∈ elementaryGroup s I by rw [m]; exact signed_mem s d e ij t)

omit [DecidableEq I] in
theorem polar_index [Finite K] (s : Shape K) (n : 0 < Fintype.card I) :
    (elementaryGroup s I).relIndex (polar s I) ≤ Nat.card (V I K)^3 := by
  haveI : Finite (Aut I K) := finite_aut
  have h := (roots s I).wide_factor n (by intro e; contradiction)
  change ((group s I).region true Set.univ).relIndex ⊤ ≤ _ at h
  rw [relIndex_top_right] at h
  exact (index_antitone (region s I)).trans h

end QIso.Trim

