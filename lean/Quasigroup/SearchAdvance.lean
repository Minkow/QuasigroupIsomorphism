import Quasigroup.SearchTests
import Quasigroup.SolubleOrder

/-! A nonabelian lift enlarges the paid subgroup and strictly
shrinks the centralizer. No equality check on implicit groups is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

variable {W : List J} (d : Stage s π R T) (c : Chosen s π R W N a)

namespace Chosen
include c

theorem preimage : ((s.image W).map π).comap π = s.image W :=
  comap_map_eq_self c.base

theorem normal : (s.image W).Normal :=
  c.preimage ▸ c.atom.normal.comap π

theorem larger : π.ker < s.image W :=
  lt_of_le_not_ge c.base (fun le => c.atom.nonzero ((Subgroup.map_eq_bot_iff _).mpr le))

variable (bad : ¬ s.image W ≤ cent (s.image W))
include bad

theorem fresh : ¬ (s.image W).map π ≤ R := by
  intro le
  have l := Subgroup.map_le_iff_le_comap.mp le
  exact bad (c.inside.trans (centralizer_le l))

theorem update (sur : Function.Surjective π) [Finite Q] [IsSolvable Q] (paid : Paid R 9) :
    Paid (R ⊔ (s.image W).map π) 9 :=
  paid.add (price_nine Q) c.atom (c.fresh bad)
    ((Subgroup.map_mono c.inside).trans (map_cent sur _))

end Chosen

def Source.advance (s : Source J G b) (N a : ℕ) (T W : List J) :=
  s.central (N*(a*a)) T W

include c d
variable [Finite J] [Finite G] [Finite Q] [IsSolvable Q] (sur : Function.Surjective π)
    (bad : ¬ s.image W ≤ cent (s.image W))

include sur bad in
theorem advance :
    Stage s π (R ⊔ (s.image W).map π) (s.advance N a T W) := by
  haveI := c.normal
  have e : (R ⊔ (s.image W).map π).comap π = R.comap π ⊔ s.image W := by
    have h : (R.comap π ⊔ s.image W).map π = R ⊔ (s.image W).map π := by
      rw [Subgroup.map_sup,map_comap_eq_self_of_surjective sur]
    rw [←h,comap_map_eq_self ((ker_le_comap π R).trans le_sup_left)]
  refine ⟨c.update bad sur d.paid,?_,?_,s.central_short ..⟩
  · rw [e]
    exact sup_le d.inside (c.inside.trans (centralizer_le (ker_le_comap π R)))
  rw [e]
  exact s.enlarge_center c.limit d.exact

omit [Finite J] [Finite Q] [IsSolvable Q] in
include bad in
theorem decrease :
    groupOf (s.advance N a T W) < groupOf T := by
  haveI := c.normal
  rw [Source.advance,s.central_ok (s.normal_cost c.limit T)]
  apply lt_of_le_not_ge inf_le_left
  intro le
  have y : s.image T ≤ cent (s.image W) :=
    Subgroup.map_le_iff_le_comap.mpr (le.trans inf_le_right)
  exact bad (c.inside.trans (d.image.symm.le.trans y))

end QIso.Soluble.Search
