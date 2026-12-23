import Quasigroup.TicketSupport
import Quasigroup.OutlineActual

/-! The batch profile of a decoded ticket uses its actual final partition and the same auxiliary coordinate space as the geometric selection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Parameters
universe u v w t
variable {α : Type u} {β : Type u} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {Ω Γ : Type u} [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
  {A : Finset Ω} {B : Finset Γ} {s k h C M : ℕ}
  {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M} {vy : VeblenYoung.{u}}

namespace Layout
variable {L U : Layout G A s k h vy} {Z : Layout J B s k h vy}
open QIso.Outline

def profile (L : Layout G A s k h vy) (ok : G.Valid) :
    Profile L.table L.selected.V where
  H := L.base ok
  E := L.colors
  locked := L.permanent ok
  pos := L.positions
  flag := L.selected.labels.flag
  tie := L.selected.labels.tie
  colors x y := by rw [L.match_color,L.in_base,L.in_base]

attribute [local irreducible] extension in
theorem becomes (ok : G.Valid) (t : J.Valid)
    (e : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V) :
    L.Joint Z e g ↔ Actual (L.profile ok) (Z.profile t) e g := by
  constructor
  · intro u
    exact ⟨u.valid.iso,fun x => (L.in_base ok x).trans ((u.valid.base x).trans
      (Z.in_base t _).symm),u.tables.unary,u.tables.binary,u.valid.tokens⟩
  intro u
  exact ⟨⟨u.prod,fun x => (L.in_base ok x).symm.trans ((u.base x).trans (Z.in_base t _)),
    u.pos⟩,u.flag,u.tie⟩

end Layout

end QIso.Geometry

