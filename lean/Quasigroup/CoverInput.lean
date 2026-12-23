import Quasigroup.CrossSites
import Quasigroup.CoverRadical

/-! A local structural input with no claims about chief factors,
small representations, or the class of the original soluble kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
open Corners Planes.PlanarSL

structure Factor (W : Type u) [Group W] (p a b : ℕ) where
  perfect : Perfect (⊤ : Subgroup W)
  closed : Extension.Closed W
  K : Type u
  [field : Field K]
  [char : CharP K p]
  m : ℕ
  large : 3 ≤ m
  threshold : a^8 < 2^(4*m-2)
  ratio : a*10 ≤ m^2*b
  f : Full K (Fin m) →* W
  sites : Covers (fun i => f (fourTest K p i))

namespace Factor
attribute [local instance] field char
variable {W : Type u} [Group W] {p a b : ℕ}

def linear (perf : Perfect (⊤ : Subgroup W)) (closed : Extension.Closed W)
    {N : Type*} [Fintype N] [DecidableEq N] {K : Type u} [Field K]
    [Fact p.Prime] [CharP K p] {m : ℕ} (dim : Fintype.card N = 4*m)
    (large : 3 ≤ m) (cut : a^8 < 2^(4*m-2)) (ratio : a*10 ≤ m^2*b)
    (g : Matrix.SpecialLinearGroup N K →* W) (onto : Function.Surjective g) :
    Factor W p a b where
  perfect := perf
  closed := closed
  K := K
  m := m
  large := large
  threshold := cut
  ratio := ratio
  f := g.comp (Weighted.regroupSL K dim).toMonoidHom
  sites := (enough K (Fin m) p (by rwa [Fintype.card_fin])).map _
    (onto.comp (Weighted.regroupSL K dim).surjective)

theorem give [Finite G] (d : Factor W p a b) (prime : p.Prime)
    (pf : Perfect (⊤ : Subgroup G)) (f : G →* W)
    (sur : Function.Surjective f) [IsSolvable f.ker] (mass : Nat.card f.ker ≤ 2^a) :
    IsPGroup p f.ker ∧ ClassLE f.ker (classCap b) := by
  haveI : Fact p.Prime := ⟨prime⟩
  exact Cross.local_result d.f d.sites d.threshold d.closed pf f sur mass d.large d.ratio

end Factor

end Cover
end QIso.Separation
