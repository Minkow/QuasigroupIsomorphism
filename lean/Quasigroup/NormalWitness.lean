import Quasigroup.Diagonal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A normal subgroup containing a noncentral witness in a perfect
group with simple central quotient contains the whole group. -/
set_option autoImplicit false
namespace QIso.Moving
open Subgroup
universe u
variable {G : Type u} [Group G]

structure Quasi (G : Type u) [Group G] : Prop where
  perfect : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤
  simple : IsSimpleGroup (G ⧸ center G)

theorem Quasi.generate (q : Quasi G) {K : Subgroup G} (n : K.Normal)
    {x : G} (hx : x ∈ K) (nc : x ∉ center G) : K = ⊤ := by
  let π := QuotientGroup.mk' (center G)
  letI := q.simple
  have full : K.map π = ⊤ := by
    rcases (n.map π (QuotientGroup.mk'_surjective _)).eq_bot_or_eq_top with zero | h
    · have t := mem_map_of_mem π hx
      rw [zero,mem_bot] at t
      exact (nc ((QuotientGroup.eq_one_iff x).mp t)).elim
    exact h
  apply eq_top_iff.mpr
  rw [← q.perfect]
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  obtain ⟨k,hk,e⟩ := Subgroup.mem_map.mp (show π a ∈ K.map π by rw [full]; exact mem_top _)
  have z : k⁻¹*a ∈ center G := QuotientGroup.eq.mp e
  have c := mem_center_iff.mp z b
  have d : ⁅a,b⁆ = k * (b*k⁻¹*b⁻¹) := by
    rw [commutatorElement_def]
    calc
      _ = k * ((k⁻¹*a)*b) * a⁻¹ * b⁻¹ := by group
      _ = _ := by rw [← c]; group
  rw [d]
  exact K.mul_mem hk (n.conj_mem _ (K.inv_mem hk) _)

theorem Quasi.part (q : Quasi G) (K : Subgroup G)
    (normal : ∀ g : G, ∀ k ∈ K, g*k*g⁻¹ ∈ K)
    {x : G} (hx : x ∈ K) (nc : x ∉ center G) : K = ⊤ :=
  q.generate ⟨fun k hk g => normal g k hk⟩ hx nc

end QIso.Moving
