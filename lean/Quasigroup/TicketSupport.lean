import Quasigroup.TicketGuard
import Quasigroup.FollowLocal

/-! Once a ticket is fixed, its joint condition is invariant under every change to the permutation outside the extension. -/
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

variable {δ : Type t} (a : α → δ) (b : β → δ)
attribute [local irreducible] extension in
theorem guard_on (L : Layout G A s k h vy) (Z : Layout J B s k h vy)
    {S : Finset δ} (inc : ∀ x ∈ L.extension, a x ∈ S) : (L.guard a b Z).On S := by
  rintro f g t ⟨q,w,m,e⟩
  exact ⟨q,w,m,fun x => (e x).trans (t _ (inc x.val x.property))⟩

end Layout

end QIso.Geometry

