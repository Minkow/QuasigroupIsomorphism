import Quasigroup.CutRouterSame
import Quasigroup.QuotientScanResult
import Quasigroup.TargetLift
import Quasigroup.ResidualScanTest
import Quasigroup.CutPlan

/-! A small action for the quotient may live in different coordinates. Only equality of its fibers with those of the natural map is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short Gluing Gluing.Calls
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C]
    {π : G →* C} {S : Subgroup G} {a n : ℕ}
set_option maxHeartbeats 980000

structure Presentation (π : G →* C) where
  data : QuotientScan.Data G
  same : ∀ x y, data.view x = data.view y ↔ π x = π y
  seeds : List G
  full : groupOf seeds = ⊤
  member : G → List G → Bool
  exact : ∀ g R, member g R = true ↔ g ∈ groupOf R

structure Route (π : G →* C) (S : Subgroup G) (a : ℕ) where
  test : G → Bool
  hit : ∀ g, test g = true ↔ g ∈ S
  back : S → S
  belongs : ∀ x, back x ∈ finalPart S a
  projects : ∀ x, π (back x).val = π x.val

structure Seed (S : Subgroup G) where
  keys : List S
  generate : groupOf keys = ⊤
  short : 2^keys.length ≤ Nat.card G

namespace Presentation
variable (p : Presentation π) [Finite G]

def check (S : Subgroup G) (g : S) (U : List S) :=
  p.member g.val (U.map S.subtype)

omit [Finite G] in
theorem correct (g : S) (U : List S) : p.check S g U = true ↔ g ∈ groupOf U :=
  Sims.member_subtype p.exact S g U

end Presentation

end QIso.CutRouter

