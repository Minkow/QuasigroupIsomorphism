import Quasigroup.CoordinateMotion
import Quasigroup.Restriction

/-! The coordinate action passes to independent subgroups inside a
restriction. No chosen splitting of the extension is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace Extension

variable {G' H' : Type*} [Group G'] [Group H'] {π' : H' →* G'}
    {M : I → Type*} [∀ i, Group (M i)] {E : Extension M π'}
    (ρ : H' →* H) (f : ∀ i, M i →* K i)
    (compat : ∀ x, ρ (E.shift x) = D.shift (product f x))
include compat

theorem intertwine (g : H') (x : ∀ i, M i) :
    product f (E.byLift g x) = D.byLift (ρ g) (product f x) := by
  apply D.inj
  rw [← compat,E.conjugate,map_mul,map_mul,map_inv,compat,D.conjugate]

theorem Respects.induced (m : D.Respects) (inj : ∀ i, Function.Injective (f i)) :
    E.Respects := by
  intro g i
  obtain ⟨k,h⟩ := m (ρ g) i
  refine ⟨k,fun x => ?_⟩
  have eq := h (product f x)
  rw [← intertwine ρ f compat] at eq
  change f i (E.byLift g x i) = 1 ↔ f k (x k) = 1 at eq
  rwa [← map_one (f i),(inj i).eq_iff,← map_one (f k),(inj k).eq_iff] at eq

end Extension

theorem Restriction.moves {M : I → Type*} [∀ i, Group (M i)] {f : ∀ i, M i →* K i}
    (s : Restriction D B f) (m : D.Respects) : s.smaller.Respects :=
  m.induced s.W.subtype f (fun _ => rfl) s.inj

end QIso.Glue.Active
