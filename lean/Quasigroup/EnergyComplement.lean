import Quasigroup.EnergyPrime

/-! A maximal disjoint subgroup is a complement when a square-free integer kills the ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  (H : AddSubgroup A) {m : ℕ}

theorem enlarge {J L : AddSubgroup A} (h : Disjoint H J) (k : Disjoint (H ⊔ J) L) :
    Disjoint H (J ⊔ L) := by
  rw [AddSubgroup.disjoint_def] at *
  intro x a b
  obtain ⟨y,t,z,u,rfl⟩ := AddSubgroup.mem_sup.mp b
  have e : z ∈ H ⊔ J := by
    exact AddSubgroup.mem_sup.mpr ⟨y+z,a,-y,J.neg_mem t,by abel⟩
  have ez := k e u
  rw [ez,add_zero] at a ⊢
  exact h a t

theorem complement [Finite A] (s : Squarefree m) (k : ∀ x : A, m • x = 0) :
    ∃ J : AddSubgroup A, Disjoint H J ∧ H ⊔ J = ⊤ := by
  let D := {J : AddSubgroup A | Disjoint H J}
  obtain ⟨J,maxi⟩ := (Set.toFinite D).exists_maximal ⟨⊥,disjoint_bot_right⟩
  refine ⟨J,maxi.1,(H ⊔ J).eq_top_iff'.mpr ?_⟩
  intro x
  by_contra a
  obtain ⟨p,q,y,v,w⟩ := escape (H ⊔ J) s (k x) a
  have t := free_line (H ⊔ J) q v w
  have e := maxi.eq_of_ge (enlarge H maxi.1 t) le_sup_left
  have g : y ∈ J := by
    rw [← e]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)
  exact w (AddSubgroup.mem_sup_right g)

end QIso.Energy

