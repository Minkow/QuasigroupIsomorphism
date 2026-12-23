import Quasigroup.WittScalarLift

/-! Normalize the first nonzero prime-field coordinate of the unit. This works when the field degree is divisible by the characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


variable (p : ℕ) [Fact p.Prime] (K : Type v) [Field K] [Module (ZMod p) K]
  [FiniteDimensional (ZMod p) K]

def coordinateList := (List.finRange (finrank (ZMod p) K)).map fun i =>
  let f := (finBasis (ZMod p) K).coord i
  ((f 1)⁻¹ • f).toAddMonoidHom

def character := pick (coordinateList p K) (fun f => decide (f 1 = 1)) 0

theorem character_one : character p K 1 = 1 := by
  let b := finBasis (ZMod p) K
  obtain ⟨i,t⟩ : ∃ i, b.coord i 1 ≠ 0 := by
    by_contra! h
    exact one_ne_zero (b.repr.injective ((Finsupp.ext h).trans (map_zero b.repr).symm))
  have u := picked (coordinateList p K) (fun f => decide (f 1 = 1)) 0
    ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,decide_eq_true (inv_mul_cancel₀ t)⟩
  exact of_decide_eq_true u.2

end QIso.Polar

