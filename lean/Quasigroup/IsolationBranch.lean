import Quasigroup.IsolationRun

/-! All calls share the same representation, restricted generator list and base. Only the target colors of the branch are shifted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Short Schreier Glue Shifts Carry Wiring Wiring.Copies ExplicitPosition
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))
variable {A : Finset ℕ}
variable [Finite G] [Fintype I] [∀ i, Fintype (J i)]
   {B} {D : Board G} {m d n k w : ℕ} {X : Sigma J → Axis.{u}}
   {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
   {V : List Y} {S : List G}

namespace Run
variable (R : Run B A X D V S a b m d n k w)

omit [Finite G] [Finite Y] [DecidableEq Y] in
include R in
theorem on_cut :
    letI := MulAction.compHom Y (joint B).subtype
    Sims.Base (⊤ : Subgroup (joint B)) V :=
  Sims.base_over (joint B).subtype V (joint B).subtype_injective R.base

abbrev Data (t : G) :=
  letI := MulAction.compHom Y (joint B).subtype
  R.model.Options R.budget R.localData.localInputs R.degree R.on_cut R.split.all R.cap
    (restrictBoard (joint B) D t) R.first R.room

def reference (t : G) : R.Data t :=
  letI := MulAction.compHom Y (joint B).subtype
  R.model.standard R.budget R.localData.localInputs R.degree R.on_cut R.split.all R.cap
    (restrictBoard (joint B) D t) R.first R.room

def solve (options : ∀ t, R.Data t) (t : G) : (restrictBoard (joint B) D t).Answer :=
  letI := MulAction.compHom Y (joint B).subtype
  R.model.compute R.budget R.localData.localInputs R.degree R.on_cut R.split.all R.cap
    (restrictBoard (joint B) D t) R.first R.room (options t)

theorem terminal_size (t : G) :
    letI := MulAction.compHom Y (joint B).subtype
    (R.model.route R.localData.localInputs R.degree R.on_cut R.split.all R.cap
      (restrictBoard (joint B) D t)).last.degree ≤ n :=
  letI := MulAction.compHom Y (joint B).subtype
  R.model.last R.localData.localInputs R.degree R.on_cut R.split.all R.cap
    (restrictBoard (joint B) D t) R.first R.room

end Run
end QIso.Isolation

