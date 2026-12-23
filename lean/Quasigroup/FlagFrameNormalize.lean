import Quasigroup.FlagFrameCombine

/-! Every failure of the two numerical tests gives an actual branching family on flags. Decode the offending adjacent pair within its original row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}
variable {S : F.stabilizer → Prop}

theorem ready_or_divide : FlagBudget.Normal τ F.record ∨ F.Divide τ S := by
  by_cases q : F.Divide τ S
  · exact Or.inr q
  left
  intro L m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  constructor
  · intro x u
    obtain ⟨⟨D,b⟩,v,e⟩ := List.mem_map.mp u
    cases b with
    | false => simp [Mark.piece] at e
    | true =>
      simp [Mark.piece] at e
      subst x
      let j : F.Key := ⟨i,⟨D,true⟩,mem_filter.mpr ⟨List.mem_toFinset.mpr v,rfl⟩⟩
      exact le_of_not_gt fun h => q (F.finish j h.le)
  intro l r x y e
  obtain ⟨P,R,u,t,_⟩ := List.map_eq_append_iff.mp e
  obtain ⟨L,M,w,_,z⟩ := List.map_eq_append_iff.mp t
  obtain ⟨⟨D,a⟩,T,f,p,j⟩ := List.map_eq_cons_iff.mp z
  obtain ⟨⟨E,b⟩,k,v⟩ := List.map_eq_singleton_iff.mp j
  cases a <;> cases b <;> simp [Mark.piece] at p v
  subst x
  subst y
  rw [w,f,k] at u
  exact lt_of_not_ge fun h => q (F.combine u h)

end Atlas

end QIso.FlagFrame

