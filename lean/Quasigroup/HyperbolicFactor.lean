import Quasigroup.HyperbolicPlaneCoverage
import Quasigroup.CoverEndpoint

/-! Feed two-site generation into separation. The plane ordering is internal and the cover need not be constructed by the algorithm. -/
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

def factor_of_lift (dim : Fintype.card I = 4*m) (size : 4 ≤ m)
    (cut : a^8 < 2^(4*m-2)) (ratio : a*10 ≤ m^2*b)
    (sign : p = 2 → s.η = -1)
    (h : Extension.Central π.ker) (image : π.range = elementaryGroup s I)
    (pf : Perfect (⊤ : Subgroup W)) (closed : Extension.Closed W)
    (f : SpecialLinearGroup I K →* W) (comm : ∀ L, π (f L) = levi s L) :
    Cover.Factor W p a b :=
  let e : I ≃ Fin 2 × PairIndex (Fin m) := Fintype.equivOfCardEq (by
    rw [dim]; simp [PairIndex]; omega)
  { perfect := pf
    closed := closed
    K := K
    m := m
    large := by omega
    threshold := cut
    ratio := ratio
    f := f.comp (planeOrder e K).toMonoidHom
    sites := levi_coverage e (by rw [Fintype.card_fin]; omega) (by omega)
      sign h image pf f comm }

omit [DecidableEq I] in
theorem internal_perfect (s : Shape K) (r : 4 < Fintype.card I) :
    Perfect (⊤ : Subgroup (elementaryGroup s I)) :=
  Cover.internal (perfect s r)

end QIso.Hyperbolic

