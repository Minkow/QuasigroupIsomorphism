import Quasigroup.SignedDuoSquare

/-! Each prime-field component of a sesquilinear form is bilinear.
Using a basis of the field suffices to recover the field-valued identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

def fieldForm (s : Shape K) (I : Type v) [Fintype I] (ψ : K →+ ZMod p) :
    LinearMap.BilinForm (ZMod p) (V I K) :=
  (AddMonoidHom.mk' (fun x : V I K =>
    (AddMonoidHom.mk' (fun y : V I K => ψ (s.form x y))
      (fun y z => by dsimp only; rw [s.add_form,map_add])).toZModLinearMap p) (by
        intro x y
        apply LinearMap.ext
        intro z
        change ψ (s.form (x+y) z) = ψ (s.form x z) + ψ (s.form y z)
        rw [s.form_add,map_add])).toZModLinearMap p

abbrev Letters (p : ℕ) (K : Type*) [Field K] [Module (ZMod p) K] :=
  Fin (finrank (ZMod p) K)

def scalar (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Module (ZMod p) K] [Finite K]
    (j : Letters p K) : K →+ ZMod p :=
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  AddMonoidHom.mk' (fun x => (finBasis (ZMod p) K).equivFun x j)
    (fun x y => by dsimp only; rw [map_add,Pi.add_apply])

theorem scalar_ext (e : ∀ j, scalar p K j x = scalar p K j y) : x = y := by
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  exact (finBasis (ZMod p) K).equivFun.injective (funext e)

omit [DecidableEq I] [Finite K] in
theorem fieldForm_apply (s : Shape K) (ψ : K →+ ZMod p) (v w : V I K) :
    fieldForm s I ψ v w = ψ (s.form v w) := rfl

theorem fieldForm_right (one : ψ 1 = 1) (v : V I K)
    (e : ∀ w, fieldForm s I ψ w v = 0) : v = 0 := by
  apply (s.total (I := I) one).injective
  rw [map_zero]
  exact AddMonoidHom.ext e

theorem fieldForm_left (one : ψ 1 = 1) (v : V I K)
    (e : ∀ w, fieldForm s I ψ v w = 0) : v = 0 := by
  letI : FiniteDimensional (ZMod p) (V I K) := Module.Finite.of_finite
  by_contra ne
  obtain ⟨f,hf,_⟩ := (⊥ : Submodule (ZMod p) (V I K)).exists_dual_map_eq_bot_of_notMem
    (x := v) ne inferInstance
  obtain ⟨w,hw⟩ := (s.total (I := I) one).surjective f.toAddMonoidHom
  exact hf ((DFunLike.congr_fun hw v).symm.trans (e w))

end QIso.Signed
