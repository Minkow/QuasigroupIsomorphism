import Quasigroup.HyperbolicPlaneSeeds
import Quasigroup.CornersShadows

/-! The original four-coordinate tests in the Levi image. Every rotation used above that centralizes the individual planes also centralizes these tests. -/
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

def planeOrder (K : Type u) [Field K] : Full K J ≃* SpecialLinearGroup I K :=
  (regroup K J).symm.trans (BlockTest.Standard.reindex K e)

theorem test_order (s : Shape K) (p : ℕ) (j : J) :
    levi s (planeOrder e K (fourTest K p j)) = planeMap s e (test K p j) := by
  rw [planeOrder,MulEquiv.trans_apply,fourTest,MulEquiv.symm_apply_apply]
  rfl

theorem test_commute (h : ∀ i, Commute g (actOn s e i (PlanarSL.turn K p))) (j : J) :
    Commute g (levi s (planeOrder e K (fourTest K p j))) := by
  rw [test_order,test,map_mul,map_inv]
  exact (h (true,j)).inv_right.mul_right (h (false,j))

theorem carry_all [Fact p.Prime] [CharP K p]
    (size : 3 ≤ Fintype.card J) (h : Extension.Central π.ker)
    (f : Full K J →* W) (l : ∀ i j, i ≠ j → twoSites (fun i => f (fourTest K p i)) i j ≤ U)
    (comm : ∀ L, π (f L) = levi s (planeOrder e K L))
    (m : g ∈ π.range) (t : ∀ i, Commute g (actOn s e i (PlanarSL.turn K p))) :
    Carries s (U.map π) g := by
  apply carries
  rintro _ ⟨L,rfl⟩
  obtain ⟨M,rfl⟩ := (planeOrder e K).surjective L
  rw [copy_apply,←comm]
  apply (enough K J p size).rotated h f l m _ M
  intro j
  rw [comm]
  exact test_commute e t j

end QIso.Hyperbolic

