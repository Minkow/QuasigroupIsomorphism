import Quasigroup.HyperbolicPlaneSystem

/-! Two-site generation for any perfect central cover admitting a lift of the Levi copy. The cover itself need not act faithfully on the hyperbolic space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}
open Matrix Planes Planes.PlanarSL Corners Separation
variable [DecidableEq I] {J : Type w} [Fintype J]
    {p : ℕ} {W : Type z} [Group W] {π : W →* Aut I K}
    {U : Subgroup W} (e : I ≃ Fin 2 × PairIndex J)

theorem plane_coverage [Fact p.Prime] [CharP K p]
    (size : 3 ≤ Fintype.card J) (rank : 12 < Fintype.card I) (sign : p = 2 → s.η = -1)
    (h : Extension.Central π.ker) (image : π.range = elementaryGroup s I)
    (pf : Perfect (⊤ : Subgroup W)) (f : Full K J →* W)
    (comm : ∀ L, π (f L) = levi s (planeOrder e K L)) :
    Covers (fun i => f (fourTest K p i)) := by
  intro U l
  apply Corners.whole h pf
  rw [image]
  have ex : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  apply from_planes s e p sign rank _ _ (false,Classical.choice ex)
  · exact carry_all e size h f l comm π.range.one_mem (fun _ => Commute.one_left _)
  intro g m c
  exact carry_all e size h f l comm (image.symm ▸ m) c

theorem levi_coverage [Fact p.Prime] [CharP K p]
    (size : 3 ≤ Fintype.card J) (rank : 12 < Fintype.card I) (sign : p = 2 → s.η = -1)
    (h : Extension.Central π.ker) (image : π.range = elementaryGroup s I)
    (pf : Perfect (⊤ : Subgroup W)) (f : SpecialLinearGroup I K →* W)
    (comm : ∀ L, π (f L) = levi s L) :
    Covers (fun i => f (planeOrder e K (fourTest K p i))) :=
  plane_coverage e size rank sign h image pf (f.comp (planeOrder e K).toMonoidHom)
    (fun L => comm (planeOrder e K L))

end QIso.Hyperbolic

