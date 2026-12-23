import Quasigroup.ParaPair
import Quasigroup.ParaSquare
import Quasigroup.RectanglePolar

/-! A single additive coordinate on the field gives an exact isomorphism
with the full prime-field dual. Trace normalization is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

open BlockTest
variable {p : ℕ} [Fact p.Prime] {ψ : K →+ ZMod p}

variable {W : Type w} [AddCommGroup W]

def toDual (ψ : K →+ ZMod p) (B : W → W → K)
    (l : ∀ x y z, B (x+y) z = B x z + B y z) (r : ∀ x y z, B x (y+z) = B x y + B x z) :
    W →+ Covector p W :=
  AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun x => ψ (B x y)) (by
    intro a b
    simp only [l,map_add])) (by
      intro a b
      apply AddMonoidHom.ext
      intro x
      change ψ (B x (a+b)) = ψ (B x a) + ψ (B x b)
      rw [r,map_add])

def dualize [Module (ZMod p) W] [Finite W] (one : ψ 1 = 1) (B : W → W → K)
    (l : ∀ x y z, B (x+y) z = B x z + B y z) (r : ∀ x y z, B x (y+z) = B x y + B x z)
    (full : ∀ {y}, y ≠ 0 → ∀ t, ∃ x, B x y = t) : W ≃+ Covector p W := by
  letI : Finite (Covector p W) :=
    Finite.of_injective (fun f : W →+ ZMod p => (f : W → ZMod p))
      (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  refine AddEquiv.ofBijective (toDual ψ B l r)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,(SmallIndex.characters p W).symm⟩)
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  by_contra ne
  obtain ⟨x,e⟩ := full ne 1
  have u : ψ (B x y) = 0 := DFunLike.congr_fun h x
  rw [e,one] at u
  exact one_ne_zero u

namespace Shape
variable (s : Shape K) [Finite K] [Module (ZMod p) K] (one : ψ 1 = 1)

def second : (I → K) ≃+ Covector p (I → K) :=
  dualize one s.half s.half_add s.add_half s.onto_half

def total : V I K ≃+ Covector p (V I K) :=
  dualize one s.form s.form_add s.add_form s.onto_form

theorem second_apply (x y : I → K) : s.second one y x = ψ (s.half x y) := rfl

theorem total_apply (x y : V I K) : s.total one y x = ψ (s.form x y) := rfl

end Shape

end QIso.Parabolic
