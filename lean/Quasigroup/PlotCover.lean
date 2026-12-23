import Quasigroup.PlotPlan

/-! Exact criterion for a successful cover. If the final residual is nonempty a missed original tuple exists, including when some graphs overlap. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
namespace Plan
variable (p : Plan s) (M : Finset (Cell s →+ B.V)) (P : Cell (B::s) → Prop)

theorem decompose (x : Cell s) (y : B.V) :
    (∃ g ∈ (step M p).names, g.hit (join x y)) ↔
      (∃ L ∈ M, L x = y) ∨ ∃ g ∈ p.names, g.hit x := by
  simp only [names,List.mem_append,List.mem_map,mem_toList]
  constructor
  · rintro ⟨g,h,v⟩
    rcases h with ⟨L,a,rfl⟩|⟨d,e,rfl⟩
    · exact Or.inl ⟨L,a,(Chart.last_hit _ _ _).mp v⟩
    exact Or.inr ⟨d,e,(Chart.old_hit _ _ _).mp v⟩
  rintro (⟨L,a,v⟩|⟨d,e,v⟩)
  · exact ⟨.last L,Or.inl ⟨L,a,rfl⟩,(Chart.last_hit _ _ _).mpr v⟩
  exact ⟨.old d,Or.inr ⟨d,e,rfl⟩,(Chart.old_hit _ _ _).mpr v⟩

theorem one_step : (step M p).Covers P ↔ p.Covers (residual P M) := by
  constructor
  · intro h x t
    obtain ⟨y,a,b⟩ := (incidence P M x).mp t
    exact ((decompose p M x y).mp (h _ a)).resolve_left
      (fun ⟨L,i,e⟩ => b L i e)
  intro h z
  apply by_parts (B := B) (s := s) (P := fun w => P w →
    ∃ g ∈ (step M p).names, g.hit w) _ z
  intro x y t
  apply (decompose p M x y).mpr
  rcases Sparse.partition (fibers P) M ((fiber P x y).mpr t) with r|r
  · exact Or.inr (h x r)
  exact Or.inl r

theorem iff_final (Q : Cell s → Prop) : p.Covers Q ↔ ¬ p.finalSet Q 0 := by
  induction p with
  | empty =>
    constructor
    · intro h t
      obtain ⟨_,e,_⟩ := h 0 t
      exact List.not_mem_nil e
    intro h z v
    rw [constant z] at v
    exact (h v).elim
  | step M p ih =>
    rw [one_step,finalSet]
    exact ih _

end Plan

end QIso.Plot

