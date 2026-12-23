import Quasigroup.AxisStepsRestrict

/-! Irreducibility of an actual additive quotient follows from a maximal invariant cut. The source may be given by a partial relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
def Simple (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] : Prop :=
  Nontrivial V ∧ ∀ A : AddSubgroup V, InvariantUnder G A → A = ⊥ ∨ A = ⊤

def Gap (G : Type u) [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    (D E : AddSubgroup V) : Prop :=
  D < E ∧ ∀ T : AddSubgroup V, InvariantUnder G T → T < E → D ≤ T → T ≤ D

variable (R : Section G V X)

def antecedent (A : AddSubgroup X) : AddSubgroup V where
  carrier := {x | ∃ y ∈ A, R.rel x y}
  zero_mem' := ⟨0,A.zero_mem,R.zero⟩
  add_mem' := fun ⟨_,a,h⟩ ⟨_,b,k⟩ => ⟨_,A.add_mem a b,R.add h k⟩
  neg_mem' := fun ⟨_,a,h⟩ => ⟨_,A.neg_mem a,R.neg h⟩

theorem simple (g : Gap G R.kernel R.domain) : Simple G X := by
  constructor
  · by_contra! h
    apply g.1.not_ge
    rintro x ⟨y,e⟩
    exact (show R.rel x 0 by rwa [←Subsingleton.elim y (0 : X)])
  intro A m
  have l : R.kernel ≤ antecedent R A := fun _ t => ⟨0,A.zero_mem,t⟩
  have r : antecedent R A ≤ R.domain := by
    rintro x ⟨y,_,e⟩
    exact ⟨y,e⟩
  have inv : InvariantUnder G (antecedent R A) := by
    rintro u x ⟨y,my,e⟩
    exact ⟨_,m u _ my,R.equiv u e⟩
  rcases r.eq_or_lt with eq|lt
  · right
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x,h⟩ := R.onto y
    obtain ⟨z,zA,f⟩ := eq.ge (show x ∈ R.domain from ⟨y,h⟩)
    rwa [R.unique h f]
  left
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,h⟩ := R.onto y
  exact R.unique h (g.2 _ inv lt l ⟨y,hy,h⟩)

theorem factor (h : InvariantUnder G D) (k : InvariantUnder G E) (g : Gap G D E) :
    letI := Section.layerAct h k
    Simple G (Section.Layer D E) := by
  letI := Section.layerAct h k
  apply simple (Section.layer h k)
  rwa [Section.kernel_eq h k g.1.le,Section.domain_eq]

end QIso.AxisSteps

