import Quasigroup.CrossSites

/-! A perfect central extension needs only one covering family of sites. Its own central extensions are never queried in the local proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000

open Corners Planes.PlanarSL
variable {C : Type u} [Group C]


structure Test (W : Type u) [Group W] (p a b : ℕ) where
  K : Type u
  [field : Field K]
  [char : CharP K p]
  m : ℕ
  large : 3 ≤ m
  threshold : a^8 < 2^(4*m-2)
  ratio : a*10 ≤ m^2*b
  f : Full K (Fin m) →* W
  sites : Covers (fun i => f (fourTest K p i))

def Tests (C : Type u) [Group C] (p a b : ℕ) : Prop :=
  ∀ {Y : Type u} [Group Y] [Finite Y] (f : Y →* C), Function.Surjective f →
    Perfect (⊤ : Subgroup Y) → Central f.ker → Nonempty (Test Y p a b)

attribute [local instance] Test.field Test.char

theorem Test.estimate [Finite G] [Fact p.Prime] (D : Test W p a b)
    (pf : Perfect (⊤ : Subgroup G)) (q : G →* W)
    (sur : Function.Surjective q) [IsSolvable q.ker]
    (mass : Nat.card q.ker ≤ 2^a) (span : q.ker ≤ part q) :
    IsPGroup p q.ker ∧ ClassLE q.ker (classCap b) := by
  have gap : Cross.Gap W p (a^4) := Cross.gap_sites D.f D.sites D.threshold
  have pg := prime_of_span (Cross.Gap.chief (Fact.out : p.Prime) gap) pf q sur mass span
  let e := (QuotientGroup.quotientKerEquivOfSurjective q sur).symm
  exact ⟨pg,Planes.PlanarSL.class_bound D.K (Fin D.m) p (e.toMonoidHom.comp D.f)
    pg span (by rw [Fintype.card_fin]; exact D.large) mass
    (by rw [Fintype.card_fin]; exact D.ratio) (D.sites.map e.toMonoidHom e.surjective)⟩

theorem local_bound [Finite G] [Fact p.Prime] (d : Tests W p a b)
    (pf : Perfect (⊤ : Subgroup G)) (q : G →* W)
    (sur : Function.Surjective q) [IsSolvable q.ker] (mass : Nat.card q.ker ≤ 2^a) :
    IsPGroup p (part q) ∧ ClassLE (part q) (classCap b) := by
  obtain ⟨D⟩ := d (centralMap q) (lifted_full sur (below q))
    (perfect_quotient pf _) (central q)
  let f := QuotientGroup.mk' (part q)
  have j : f.ker = part q := QuotientGroup.ker_mk' _
  have le : f.ker ≤ q.ker := j.le.trans (below q)
  haveI : IsSolvable f.ker := solvable_of_solvable_injective (f := inclusion le)
    (fun _ _ e => Subtype.ext (congrArg (fun v : q.ker => v.val) e))
  have w := D.estimate pf f (QuotientGroup.mk'_surjective _)
    ((Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le)).trans mass) (spans q pf)
  rwa [j] at w

end QIso.Separation.InnerLayer

