import Quasigroup.HyperbolicOpposite

/-! The same linear support bound applies after every safe change of coordinates. The subgroup in the ambient linear group need not be normal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {r t : I → K}

variable [Finite K] (P : Subgroup (Aut I K))

theorem copy_index (e : Safe s g) :
    (P.comap (copy s g)).index ≤ P.relIndex (group s []) := by
  letI : Finite (Aut I K) := Finite.of_injective (fun t : Aut I K => (⇑t : V I K → V I K))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_le_of_le_right (copy_le e) Subgroup.index_ne_zero_of_finite

theorem copy_tests {b : ℝ} (e : Safe s g) (p : 0 ≤ b) (r : 200*(1+b) ≤ Fintype.card I)
    (m : Real.logb (Nat.card K) (P.relIndex (group s [])) ≤ b*Fintype.card I) :
    ∃ S : List (V I K), (S.length:ℝ) ≤ 336*b ∧ Mixed s P g S := by
  obtain ⟨S,n,h⟩ := bounded_tests s (P.comap (copy s g)) p r (le_trans
    (Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K)))
      (by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite
        (H := P.comap (copy s g))))
      (by exact_mod_cast copy_index P e)) m)
  exact ⟨S,n,h.mixed⟩

end QIso.Hyperbolic

