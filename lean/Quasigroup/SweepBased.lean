import Quasigroup.SweepProblem

/-! An injection of the current subgroup into a fixed base group. The ambient representative may change at a comparison, and either state may be empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}

variable {J : Type t} [Group J] {s' : State G}

def Based (J : Type t) [Group J] (s : State G) :=
  ∀ r L, s = some (r,L) → ∃ ρ : groupOf L →* J, Function.Injective ρ

namespace Based

theorem initial (r : G) (L : List G) : Based (groupOf L) (some (r,L)) := by
  intro _ _ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨MonoidHom.id _,Function.injective_id⟩

theorem empty (J : Type t) [Group J] : Based J (none : State G) := by
  intro _ _ h
  contradiction

theorem sub (h : Based J s) (e : ∀ g, Has s' g → Has s g) : Based J s' := by
  rintro r L rfl
  cases s with
  | none => exact (show False from e r (Motion.base r L)).elim
  | some a =>
    obtain ⟨u,T⟩ := a
    have p : groupOf L ≤ groupOf T := Soluble.narrow (r := r) (u := u) e
    obtain ⟨ρ,i⟩ := h u T rfl
    exact ⟨ρ.comp (Subgroup.inclusion p),i.comp (Subgroup.inclusion_injective p)⟩

theorem test [Fintype X] (h : Based J s) (F : Motion s X Y)
    (m : G → List G → Bool) (ok : ∀ g L, m g L = true ↔ g ∈ groupOf L)
    (R : X → Y → Prop) (q : Square R) : Based J (F.test m R) :=
  h.sub fun g e => ((F.test_correct m R ok q g).mp e).choose

end Based

end QIso.Sweep

