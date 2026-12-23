import Quasigroup.TicketFrames
import Quasigroup.FollowGuard

/-! Project the simultaneous point and linear constraints to the whole input point set. No choice of a basis is recorded in the point permutation. -/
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

open Equiv
attribute [local irreducible] extension in
def guard (L : Layout G A s k h vy) (Z : Layout J B s k h vy) : Follow.Guard δ where
  accepts := {e | ∃ (q : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V),
    L.Joint Z q g ∧ ∀ x, b (q x).val = e (a x.val)}
  closed := by
    rintro f ⟨q,g,m,t⟩ r ⟨v,d,u,l⟩ w ⟨y,p,h,c⟩
    refine ⟨_,_,(h.trans u.symm).trans m,?_⟩
    intro x
    have k := l (v.symm (y x))
    rw [Equiv.apply_symm_apply,c] at k
    change b (q (v.symm (y x))).val = f (r⁻¹ (w (a x.val)))
    rw [t,k,Perm.inv_apply_self]

attribute [local irreducible] extension in
theorem Readout.in_guard {e : α ≃ β} {f : Perm δ} (h : L.Readout Z e)
    (onPoints : ∀ x, b (e x) = f (a x)) :
    f ∈ (L.guard a b Z).accepts := by
  obtain ⟨q,g,u,d,o⟩ := h
  exact ⟨q,g,⟨d,o⟩,fun x => (congrArg b (u x)).trans (onPoints _)⟩

end Layout

end QIso.Geometry

