import Quasigroup.SelectionChange

/-! The optimizer may be computed independently for each ticket. A fixed origin forces the selected indices and determines the auxiliary tables up to one additive isomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w t
variable {s M C : ℕ}

namespace Ticket
open Words
variable {X : Type u} [Fintype X] [Nonempty X] {I : Type v} {Y : Type w}
  {R : Rules X s} {p : ℕ} {F : Words.Alphabet R p} {π : X → Option Y} {D : Finset I}
  {d : I → Y}

def still (R : Rules X s) : Iso R R where
  e := Equiv.refl _
  same _ _ _ _ := by simp

theorem fixed (U Z : Selection F π D d M C) (v : U.origin = Z.origin) :
    U.selected = Z.selected ∧
    ∃ g : U.V ≃+ Z.V, U.labels.Preserves Z.labels g.toEquiv ∧
      ∀ y a, U.labels.atName y a ↔ Z.labels.atName y (g a) := by
  let q := still R
  have e : ∀ x, (π x).map (Equiv.refl Y) = π (q.e x) := by
    intro x
    change (π x).map (Equiv.refl Y) = π x
    cases π x <;> rfl
  obtain ⟨g,c,_⟩ := U.maps Z q
  have b : q.e U.origin = Z.origin := v
  have a := q.atName U.capacity Z.capacity c π π (Equiv.refl Y) e U.origin
  have l := q.marking U.capacity Z.capacity c π π (Equiv.refl Y) e F F U.origin
  rw [b] at a l
  have t (y : Y) (x : U.V) : U.labels.atName y x ↔ Z.labels.atName y (g x) := a y x
  refine ⟨?_,g,l,t⟩
  ext i
  rw [U.chosen_iff,Z.chosen_iff]
  exact and_congr_right fun _ => Equiv.exists_congr g.toEquiv (t _)

end Ticket

end QIso.Geometry

