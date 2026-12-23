import Quasigroup.SweepBased

/-! The emitted group is an isomorphic copy of the parameter subgroup when the current point action separates the parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {J : Type t} [Group J]
namespace Motion

def Separates (F : Motion s X Y) :=
  ∀ g h u v, (∀ x, F.act g u x = F.act h v x) → g = h

variable (F : Motion (some (r,L)) ↥S ↥T)

omit [Fintype α] in
theorem display_inj (h : F.Separates) : Function.Injective F.display := by
  intro g k e
  apply Subtype.ext
  apply mul_left_cancel (a := r)
  apply h _ _ (move r g) (move r k)
  intro x
  rw [← slope_act,← slope_act]
  apply congrArg F.front
  apply Subtype.ext
  have a := DFunLike.congr_fun e x.val
  simpa only [display,MonoidHom.comp_apply,Padding.inside] using a

theorem write_based (D : Motion s ↥S ↥T) (h : D.Separates) (v : Based J s) :
    Based J D.write := by
  cases s with
  | none => exact Based.empty J
  | some a =>
    obtain ⟨r,L⟩ := a
    intro t R e
    have eq : (internal L).map D.display = R := (Prod.mk.inj (Option.some.inj e)).2
    obtain ⟨ρ,i⟩ := v r L rfl
    have p : groupOf R = D.display.range := by
      rw [← eq,Sims.project,internal_all]
      exact MonoidHom.range_eq_map D.display |>.symm
    rw [p]
    let b := MulEquiv.ofBijective D.display.rangeRestrict
      ⟨fun _ _ a => D.display_inj h (congrArg Subtype.val a),D.display.rangeRestrict_surjective⟩
    exact ⟨ρ.comp b.symm.toMonoidHom,i.comp b.symm.injective⟩

end Motion

end QIso.Sweep

