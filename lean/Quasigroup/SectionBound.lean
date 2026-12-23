import Quasigroup.CompositionMass
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Section bound for a product of simple groups (§7, Z12b)

An occurrence has its own coordinate, even if all the factors are
isomorphic. At a chosen coordinate we pass to its kernel. Surjectivity
on the remaining coordinates is retained by prescribing identity at
the removed coordinate.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Factors
open Subgroup Finset Diagonal
universe u v w
variable {G : Type u} [Group G] [Finite G] {H : Type v} [Group H] [Finite H]

def xi (G : Type*) [Group G] [Finite G] : ℝ := (has_mass G).choose

theorem xi_mass (G : Type*) [Group G] [Finite G] : Mass G (xi G) :=
  (has_mass G).choose_spec

theorem budget_iff {r : ℝ} : Budget G r ↔ xi G ≤ r :=
  ⟨(xi_mass G).le,fun h => ((xi_mass G).paid.widen h)⟩

theorem xi_nonneg (G : Type*) [Group G] [Finite G] : 0 ≤ xi G :=
  Paid.nonneg (xi_mass G).paid

theorem xi_le_bits (G : Type*) [Group G] [Finite G] : xi G ≤ bits G :=
  (xi_mass G).le (Budget.total G)

theorem xi_abelian (h : ∀ a b : G, a*b = b*a) : xi G = 0 :=
  (xi_mass G).unique (.comm h)

theorem xi_simple [IsSimpleGroup G] (h : Nonabelian G) : xi G = bits G :=
  (xi_mass G).unique (.simple h)

theorem xi_injective (f : G →* H) (hf : Function.Injective f) : xi G ≤ xi H :=
  budget_iff.mp ((xi_mass H).paid.restrict f hf)

theorem xi_subgroup (A : Subgroup G) : xi A ≤ xi G :=
  xi_injective A.subtype A.subtype_injective

theorem xi_quotient (f : G →* H) (hf : Function.Surjective f) : xi H ≤ xi G :=
  budget_iff.mp ((xi_mass G).paid.image f hf)

theorem xi_section (A : Subgroup G) (f : A →* H) (hf : Function.Surjective f) :
    xi H ≤ xi G := (xi_quotient f hf).trans (xi_subgroup A)

theorem xi_le_extension (f : G →* H) : xi G ≤ xi f.ker + xi H :=
  budget_iff.mp (Budget.extend f (xi_mass _).paid (xi_mass _).paid)

theorem xi_extension (f : G →* H) (hf : Function.Surjective f) :
    xi G = xi f.ker + xi H := by
  refine le_antisymm (xi_le_extension f) ?_
  obtain ⟨a,b,le,p,q⟩ := (xi_mass G).paid.split f hf
  exact (add_le_add (budget_iff.mp p) (budget_iff.mp q)).trans le

variable {I : Type w} {T : I → Type v} [∀ i, Group (T i)] [∀ i, Finite (T i)]

/-- A slightly stronger statement permits arbitrary finite target groups. -/
theorem joint_quotient (S : Finset I) (f : ∀ i, G →* T i)
    (onto : ∀ t : ∀ i, T i, ∃ g, ∀ i ∈ S, f i g = t i) :
    ∑ i ∈ S, xi (T i) ≤ xi G := by
  classical
  induction S using Finset.induction_on generalizing G with
  | empty => simpa using xi_nonneg G
  | @insert i S hi ih =>
    have surj : Function.Surjective (f i) := by
      intro t
      obtain ⟨g,hg⟩ := onto (Function.update 1 i t)
      exact ⟨g,by simpa using hg i (mem_insert_self _ _)⟩
    have h : ∑ j ∈ S, xi (T j) ≤ xi (f i).ker := by
      refine ih (fun j => (f j).comp (f i).ker.subtype) ?_
      intro t
      obtain ⟨g,hg⟩ := onto (Function.update t i 1)
      have hgi : f i g = 1 := by simpa using hg i (mem_insert_self _ _)
      refine ⟨⟨g,hgi⟩,?_⟩
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      exact (hg j (mem_insert_of_mem hj)).trans (Function.update_of_ne ne _ _)
    rw [sum_insert hi,xi_extension _ surj,add_comm (xi (T i))]
    exact add_le_add_right h _

theorem section_bound [Fintype I] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Nonabelian (T i)) (A : Subgroup G)
    (f : A →* (∀ i, T i)) (hf : Function.Surjective f) :
    ∑ i, Real.logb 2 (Nat.card (T i)) ≤ xi G := by
  have h : ∑ i, xi (T i) ≤ xi A := by
    refine joint_quotient univ (fun i => (Pi.evalMonoidHom T i).comp f) ?_
    intro t
    obtain ⟨g,rfl⟩ := hf t
    exact ⟨g,fun _ _ => rfl⟩
  simpa only [fun i => xi_simple (nonab i),bits] using h.trans (xi_subgroup A)

end QIso.Factors
