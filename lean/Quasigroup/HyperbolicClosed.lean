import Quasigroup.HyperbolicFactor
import Quasigroup.ClosedPullback
import Quasigroup.OrdinaryCoordinates

/-! For a finite central cover the lift need not be an input. Use central closedness of the linear group only in the case with a nontrivial kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
open Matrix Planes Planes.PlanarSL Corners Separation
variable [DecidableEq I] {p m a b : ℕ} [Fact p.Prime] [CharP K p]
    {W : Type u} [Group W] {π : W →* Aut I K}

theorem central_factor [Finite K] [Finite W] (dim : Fintype.card I = 4*m) (size : 4 ≤ m)
    (cut : a^8 < 2^(4*m-2)) (ratio : a*10 ≤ m^2*b) (sign : p = 2 → s.η = -1)
    (h : Extension.Central π.ker) (image : π.range = elementaryGroup s I)
    (pf : Perfect (⊤ : Subgroup W)) (closed : Extension.Closed W)
    (linear : Extension.Closed (SpecialLinearGroup I K)) :
    Nonempty (Cover.Factor W p a b) := by
  have inc : (levi (I := I) s).range ≤ π.range := by
    rw [image]
    rintro _ ⟨L,rfl⟩
    exact levi_mem s L
  obtain ⟨f,comm⟩ := linear.lifts (Ordinary.perfect_sl (by omega) K) π h (levi s) inc
  exact ⟨factor_of_lift dim size cut ratio sign h image pf closed f comm⟩

def direct_factor (dim : Fintype.card I = 4*m) (size : 4 ≤ m)
    (cut : a^8 < 2^(4*m-2)) (ratio : a*10 ≤ m^2*b) (sign : p = 2 → s.η = -1)
    (closed : Extension.Closed (elementaryGroup s I)) :
    Cover.Factor (elementaryGroup s I) p a b :=
  let E := elementaryGroup s I
  let f := (levi s).codRestrict E (levi_mem s)
  have h : Extension.Central E.subtype.ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr E.subtype_injective]
    exact Extension.central_iff.mpr bot_le
  factor_of_lift dim size cut ratio sign h E.range_subtype (internal_perfect s (by omega))
    closed f (fun _ => rfl)

end QIso.Hyperbolic

