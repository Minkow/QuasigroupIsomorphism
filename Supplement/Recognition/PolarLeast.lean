import Supplement.Recognition.FrameCounts
import Supplement.Recognition.LocalSpace

/-!
# Recognition of the polar point action

Among subgroups normalizing a p-subgroup of order greater than two,
the ones of least index are exactly the singular point stabilizers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (hi : 9 ≤ finrank K V) {O : Model K V}
  {G : Type u} [Group G] (C : Cover (Derived O) G)

abbrev polarAction := C.act (polar_admits O)

include hi

theorem has_points (O : Model K V) : Nonempty (PolarPoint O) := by
  obtain ⟨x,h⟩ := extend_singular hi O ⊥ (by rw [finrank_bot]; omega)
  exact ⟨Point.ofVec K h.nz h.good⟩

theorem polar_transitive : Transitive (polarAction C) := by
  intro X Y
  obtain ⟨g,e⟩ := sing_one hi X.nz Y.nz X.good Y.good
  obtain ⟨t,h,_⟩ := mimic_two O hi g X.vec 0
  exact ⟨_,C.hit _ t X.nz X.mem (by rw [h,e]; exact Y.mem)⟩

variable [Finite G] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem polar_minimal (A : Subgroup G) (l : Local p A) (d : A.index ≤ Nat.card (PolarPoint O)) :
    ∃ X, A = stab (polarAction C) X := by
  letI := Implementer.finiteLinear K V
  obtain ⟨U,n,h,s⟩ := local_singular (inside O) (l.lift C.π C.onto C.central)
  have size : finrank K U ≤ 1 := by
    by_contra! b
    have k := higher_index hi s h b
    rw [A.index_comap_of_surjective C.onto] at k
    exact d.not_gt k
  obtain ⟨x,m,a⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  let X : PolarPoint O := Point.ofVec K a (h.singular m)
  letI : FiniteDimensional K U := Module.Finite.of_finite
  have t : X.line = U := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem x U).mpr m)
    (le_antisymm (Submodule.finrank_mono ((span_singleton_le_iff_mem x U).mpr m))
      (size.trans (finrank_span_singleton a).ge))
  refine ⟨X,index_rigid (C.fixed_of_preserves _ (by rwa [t])) ?_⟩
  rwa [(polar_transitive hi C).index X]

theorem polar_least : Least p (polarAction C) where
  moves := polar_transitive hi C
  witness X := polar_local X hi C p
  bound A l := by
    by_cases d : A.index ≤ Nat.card (PolarPoint O)
    · obtain ⟨X,rfl⟩ := polar_minimal hi C p A l d
      exact ((polar_transitive hi C).index X).ge
    exact (lt_of_not_ge d).le

theorem polar_sharp : Sharp p (polarAction C) :=
  fun A l e => polar_minimal hi C p A l e.le

end QIso.Supplement.Recognition
