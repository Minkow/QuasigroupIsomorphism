import Quasigroup.TicketCompletion
import Quasigroup.TicketOrigin
import Quasigroup.LayoutTransfer

/-! Equality of raw records forces equality of all structural choices. Optimizer tables are compared up to additive transport. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Parameters
universe u v w t
variable {α : Type u} {β : Type w} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {Ω Γ : Type v} [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
  {A : Finset Ω} {B : Finset Γ} {s k h C M : ℕ}
  {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M} {vy : VeblenYoung.{v}}

namespace Layout
variable {L U : Layout G A s k h vy} {Z : Layout J B s k h vy}

def fixed (L : Layout G A s k h vy) := (L.prime,L.U.F.K,L.U.F.M,L.U.F.l)

def Readout (L : Layout G A s k h vy) (Z : Layout J B s k h vy) (e : α ≃ β) :=
  ∃ (q : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V),
    (∀ x, (q x).val = e x.val) ∧ Aligned L Z q g ∧
    L.selected.labels.Preserves Z.selected.labels g.toEquiv

theorem completion_eq (same : L.U.other = U.U.other) (stamp : L.fixed = U.fixed)
    (ticket : L.ticket = U.ticket) : L.U = U.U := by
  apply Completion.trace_unique same
  obtain ⟨_,v⟩ := Prod.mk.inj stamp
  obtain ⟨a,b⟩ := Prod.mk.inj ticket
  exact Prod.ext a (Prod.ext (Prod.mk.inj b).1 v)

theorem seed_eq (same : L.U = U.U) (ticket : L.ticket = U.ticket) :
    HEq L.seeds U.seeds ∧ HEq L.selected.origin U.selected.origin := by
  cases L with
  | mk X S fx hx p hp dvdX up gap E =>
  cases U with
  | mk Y T fy hy q hq dvdY uq gap' R =>
  change X = Y at same
  subst Y
  have b := (Prod.mk.inj (Prod.mk.inj ticket).2).2
  have t := Parameters.inject (D := X.F) (vy := vy) (wide := by decide) (X.D.inject k X.start)
    (a₁ := ⟨S,E.origin⟩) (a₂ := ⟨T,R.origin⟩) b
  obtain ⟨rfl,v⟩ := Sigma.mk.inj t
  exact ⟨HEq.rfl,v⟩

end Layout

end QIso.Geometry

