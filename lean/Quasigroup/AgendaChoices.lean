import Quasigroup.AgendaSlots

/-! Store the geometric data actually used by each fork, including the uniform transport assertion for any matching of the located tables. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}
open Geometry.Stage
variable {b : Setup α n z s} {k : ℕ}

open Geometry.ZScale

structure Drop (p : Page H) (z : ℕ) where
  r : (H.scope p.mark).Slow z
  F : (data r).Rejection (H.localMark p.mark)
  clean : (H.scope p.mark).root ∉ F.smaller
  length : F.args.card ≤ z^12
  cover : ∀ {γ : Type u} [Fintype γ] {R : Table γ} (Y : Stage R) (f : (H.scope p.mark).Arrow Y),
    (F.candidates ((H.localMark p.mark).image f.action) Y.root (f.target r).third).card ≤
      p.tuples F.args.card ∧
    F.smaller.image f.action ∈ F.candidates ((H.localMark p.mark).image f.action)
      Y.root (f.target r).third

structure Chart (p : Page H) (n z : ℕ) where
  r : (H.scope p.mark).Slow z
  U : (data r).Output (H.localMark p.mark) Synthetic.veblenYoung
  growth : Real.logb 2 n / (2*z) ≤ U.growth
  space : Entropy.Window.logOrder U.selected.V ≤ 2*U.growth
  field : Real.logb 2 U.prime ≤ 25*(z:ℝ)
  cover : ∀ {γ : Type u} [Fintype γ] {R : Table γ} (Y : Stage R) (f : (H.scope p.mark).Arrow Y),
    (Parameters.pool (univ : Finset ↥((H.localMark p.mark).image f.action))
      (depth z) (bound z)).card ≤ tickets n z ∧
    ∃ Z : (f.target r).Output ((H.localMark p.mark).image f.action) Synthetic.veblenYoung,
      (f.induced r rfl).Matches U Z ∧ Z.ticket ∈ Parameters.pool univ (depth z) (bound z)

namespace Chart
variable (W : Chart p n z)

def picked := p.lift (layoutNames W.U)
def oneBlock (x : ↥W.U.extension) := p.lift (blockNames W.U x)
def both (x y : ↥W.U.extension) := W.oneBlock x ∪ W.oneBlock y

theorem within : H.spanned W.picked ⊆ p.region :=
  H.within p.mark _

theorem gain : H.gain W.picked = W.U.growth :=
  ((H.includeScope p.mark).gain _).trans (layoutGain W.U)

theorem block_sub (x : ↥W.U.extension) : W.oneBlock x ⊆ W.picked :=
  image_subset_image (blockNames_in W.U x)

theorem pair_within (x y : ↥W.U.extension) : H.spanned (W.both x y) ⊆ p.region :=
  (H.expansion_le W.picked (union_subset (W.block_sub x) (W.block_sub y))).trans W.within

theorem pair {x y : ↥W.U.extension} (m : LargePair W.U x y) :
    H.Pair (z^6) (W.oneBlock x) (W.oneBlock y) :=
  (largePair_names W.U m).includeNames (H.includeScope p.mark)

end Chart

end QIso.Agenda

