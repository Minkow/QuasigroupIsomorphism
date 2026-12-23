import Quasigroup.FlagFrameUpdate

/-! A restriction of an active quotient has to specify both its exact subgroup and a legal move of the cost ledger. Empty pieces are never inserted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}
variable {Y : AddSubgroup D.axis.V}
open FlagBudget (pointCost splitCost)
variable {t : ℝ}

def Test (D : Slice B) (τ t : ℝ) (P : AddAut D.axis.V → Prop) :=
  ∃ M : Row B, Chain D.lo M D.hi ∧
    FlagBudget.Rule τ [.live D.mass] (row M) t ∧
    (∀ g, accepts M g → D.Stable g) ∧
    ∀ g (h : D.Stable g), accepts M g ↔ P (motion h)

theorem lock {P : AddAut D.axis.V → Prop}
    (bill : FlagBudget.Rule τ [.live D.mass] [.locked D.mass] t)
    (ok : ∀ g (h : D.Stable g), D.Quiet g ↔ P (motion h)) : D.Test τ t P := by
  refine ⟨[⟨D,false⟩],⟨rfl,rfl⟩,bill,?_,?_⟩
  · exact fun g m => (accepts_single.mp m).stable
  intro g h
  rw [accepts_single,fixed_iff,ok g h]

theorem small (h : D.mass.val ≤ 20*τ) :
    D.Test τ (D.mass.val^2) (fun a => a = 1) :=
  lock (.finish _ h) (fun _ v => (motion_fixed v).symm)

theorem parts (nz : ⊥ < Y) (ne : Y < ⊤) :
    D.mass = FlagBudget.plus (D.low nz).mass (D.high ne).mass :=
  (D.low nz).mass_merge (D.high ne) rfl

theorem pair_test (nz : ⊥ < Y) (ne : Y < ⊤) (a b : Bool)
    {P : AddAut D.axis.V → Prop}
    (bill : FlagBudget.Rule τ [.live (FlagBudget.plus (D.low nz).mass (D.high ne).mass)]
      (row [⟨D.low nz,a⟩,⟨D.high ne,b⟩]) t)
    (ok : ∀ g (h : D.Stable g),
      Allows ⟨D.low nz,a⟩ g ∧ Allows ⟨D.high ne,b⟩ g ↔ P (motion h)) : D.Test τ t P := by
  refine ⟨[⟨D.low nz,a⟩,⟨D.high ne,b⟩],⟨rfl,rfl,rfl⟩,?_,?_,?_⟩
  · rwa [parts nz ne]
  · intro g k
    rw [accepts_pair] at k
    exact ⟨k.1.stable.lower,k.2.stable.upper⟩
  exact fun g h => accepts_pair.trans (ok g h)

theorem split (nz : ⊥ < Y) (ne : Y < ⊤) (l : τ/2 ≤ logOrder Y)
    (r : τ/2 ≤ Real.logb 2 Y.index) : D.Test τ (splitCost τ) (Keeps Y) := by
  rw [← D.low_bits nz] at l
  rw [← D.high_bits ne] at r
  refine pair_test nz ne true true (.split _ _ l r) ?_
  intro g h
  rw [active_iff,active_iff,← preserves h]
  exact ⟨fun m => m.1.upper,fun m => ⟨⟨h.lower,m⟩,⟨m,h.upper⟩⟩⟩

end Slice

end QIso.FlagFrame

