import Supplement.Recognition.LinearCount
import Supplement.Recognition.LocalSpace

/-!
# Recognition of points and hyperplanes in the linear case

A subgroup of least local index stabilizes a point or a dual point.
The alternative matters for a contragredient automorphism.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {G : Type u} [Group G] (C : Cover (Special K V) G)
  {A : Subgroup G} {U : Submodule K V}

theorem rank_one_point [Finite V] (h : finrank K U = 1) :
    ∃ X : OrdinaryPoint K V, X.line = U := by
  letI : FiniteDimensional K U := Module.Finite.of_finite
  have n : U ≠ ⊥ := fun e => by rw [e,finrank_bot] at h; contradiction
  obtain ⟨x,m,a⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨Point.ofVec K a trivial,Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem x U).mpr m) ((finrank_span_singleton a).trans h.symm)⟩

theorem dual_preserves [Finite V] (s : Preserves (A.comap C.π) U) :
    Preserves (A.comap (dualCover C).π) U.dualAnnihilator := by
  intro g
  obtain ⟨g,rfl⟩ := (contraSpecial K V).surjective g
  intro m f h
  rw [Subgroup.mem_comap,dual_π] at m
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  rw [contra_apply]
  have t : g⁻¹ ∈ A.comap C.π := by rw [Subgroup.mem_comap,map_inv]; exact A.inv_mem m
  exact (Submodule.mem_dualAnnihilator _).mp h _ (s _ t x hx)

variable [Finite K] [Finite V] [Finite G] (p : ℕ) [Fact p.Prime] [CharP K p]
  (hi : 2 < finrank K V)
include p hi

theorem ordinary_minimal (l : Local p A) (d : A.index ≤ Nat.card (OrdinaryPoint K V)) :
    (∃ X, A = stab (ordinaryAction C) X) ∨
      (∃ Y, A = stab (ordinaryAction (dualCover C)) Y) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨W,n,m,t⟩ := local_subspace (l.lift C.π C.onto C.central)
  have a : 0 < finrank K W := Nat.pos_of_ne_zero (mt (Submodule.finrank_eq_zero.mp) n)
  have b : finrank K W < finrank K V := by
    have z := Submodule.finrank_mono (show W ≤ ⊤ from le_top)
    rw [finrank_top] at z
    exact lt_of_le_of_ne z (fun e => m (Submodule.eq_of_le_of_finrank_eq le_top
      (e.trans (finrank_top K V).symm)))
  by_cases r : finrank K W = 1
  · obtain ⟨X,h⟩ := rank_one_point r
    left
    refine ⟨X,index_rigid (C.fixed_of_preserves _ (by rwa [h])) ?_⟩
    rwa [(ordinary_transitive p C (Or.inl hi)).index X]
  have e : finrank K W + 1 = finrank K V := by
    by_contra k
    have f := graph_large p hi t (by omega) (by omega)
    rw [A.index_comap_of_surjective C.onto] at f
    exact (d.trans_lt (ordinary_lt K V)).not_ge f
  letI := dual_finite K V
  have u := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  obtain ⟨Y,h⟩ := rank_one_point (U := W.dualAnnihilator) (by omega)
  right
  refine ⟨Y,index_rigid ((dualCover C).fixed_of_preserves _ (by
    rw [h]; exact dual_preserves C t)) ?_⟩
  have z : 2 < finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact hi
  rwa [(ordinary_transitive p (dualCover C) (Or.inl z)).index Y,dual_count]

theorem ordinary_least : Least p (ordinaryAction C) where
  moves := ordinary_transitive p C (Or.inl hi)
  witness := ordinary_local p hi C
  bound A l := by
    by_cases d : A.index ≤ Nat.card (OrdinaryPoint K V)
    · rcases ordinary_minimal C p hi l d with ⟨X,rfl⟩|⟨Y,rfl⟩
      · exact ((ordinary_transitive p C (Or.inl hi)).index X).ge
      letI := dual_finite K V
      have z : 2 < finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact hi
      rw [(ordinary_transitive p (dualCover C) (Or.inl z)).index Y,dual_count]
    exact (lt_of_not_ge d).le

end QIso.Supplement.Recognition
