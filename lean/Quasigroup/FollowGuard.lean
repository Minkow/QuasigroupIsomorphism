import Quasigroup.AgendaInitial
import Quasigroup.CosetRounds

/-! Each accumulated restriction is a possibly empty coset on the original point set. This is the semantics of a branch, independent of its compact implementation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}

structure Guard (α : Type u) where
  accepts : Set (Perm α)
  closed : Consistency.Closed accepts

namespace Guard

def all (α : Type u) : Guard α := ⟨Set.univ,fun _ _ _ _ _ _ => trivial⟩

def meet (a b : Guard α) : Guard α :=
  ⟨a.accepts ∩ b.accepts, fun x hx y hy z hz =>
    ⟨a.closed x hx.1 y hy.1 z hz.1,b.closed x hx.2 y hy.2 z hz.2⟩⟩

def every {I : Type v} (a : I → Guard α) : Guard α :=
  ⟨{g | ∀ i, g ∈ (a i).accepts},fun x hx y hy z hz i =>
    (a i).closed x (hx i) y (hy i) z (hz i)⟩

def color (A B : Set α) : Guard α where
  accepts := {g | ∀ x, x ∈ A ↔ g x ∈ B}
  closed := by
    intro f u g v d w x
    have b : g⁻¹ (d x) ∈ A ↔ d x ∈ B := by
      simpa only [Perm.apply_inv_self] using v (g⁻¹ (d x))
    exact (w x).trans (b.symm.trans (u _))

def tables (P Q : Table α) : Guard α where
  accepts := {g | P.Iso Q g}
  closed := fun x hx y hy z hz =>
    P.iso_trans P Q (e := z.trans y.symm) (f := x) (P.iso_trans Q P hz (P.iso_symm Q hy)) hx

def point (x y : α) : Guard α where
  accepts := {g | g x = y}
  closed := by
    intro a ha b hb c hc
    change a x = y at ha
    change b x = y at hb
    change c x = y at hc
    change a (b⁻¹ (c x)) = y
    rw [hc,← hb,Perm.inv_apply_self,ha,hb]

theorem coset (a : Guard α) {g} (h : g ∈ a.accepts) :
    ∃ S : Subgroup (Perm α), a.accepts = QIso.coset g S := a.closed.coset_of_mem h

end Guard

end QIso.Follow

